import Mathlib.Algebra.Group.Defs
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Set.Card
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.Choose.Dvd
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Polynomial.Eval.Defs

variable {p : ℕ} [hp : Fact p.Prime]

--  difference between this and sylow subgroup is that this is any subset
abbrev X  (G: Type) [Group G] (p n : Nat )  :=
{P : Set   G // Nat.card P = p ^ n}

-- X but a FinSet, makes the below lot easier
noncomputable def FiniteX (G : Type) [Group G] [Fintype G] (p n : Nat) :
    X G p n ≃ {s : Finset G // s.card = p ^ n} := by
  classical
  exact
  { toFun := fun S => ⟨S.1.toFinset, by rw [← Nat.card_eq_card_toFinset]; exact S.2⟩
    invFun := fun s => ⟨(s.1 : Set G), by simpa using s.2⟩
    left_inv := fun S => Subtype.ext (by simp)
    right_inv := fun s => Subtype.ext (by simp) }


lemma card_X_equals_binomial (G:Type) [Group G][Finite G] (hG: Nat.card G = m * q ^ n):
Nat.card (X G q n) = Nat.choose (m * q ^ n) (q ^ n)
:= by
  have : Fintype G := Fintype.ofFinite G
  rw [Nat.card_congr (FiniteX G q n), Nat.card_eq_fintype_card,
    Fintype.card_finset_len, ← Nat.card_eq_fintype_card, hG]


lemma lemma_3_4_i (p i : Nat)
  (h1 : p.Prime)
  -- (h2: (Nat.gcd m p) = 1)
  (h3 : 1 ≤ i ∧ i ≤ p - 1) :
p ∣  Nat.choose p i := by
  have hi0 : i ≠ 0 := by
    omega
  have hip : i < p := by
    have hp : 2 ≤ p := h1.two_le
    omega
  exact h1.dvd_choose_self hi0 hip



lemma equation_3_point_1 :
(1 + Polynomial.X : Polynomial (ZMod p)) ^p = 1 + Polynomial.X ^ p

:=  by

  rw [add_pow]

  rw [Finset.sum_eq_add_of_mem 0 p (by simp) (by simp) hp.out.ne_zero.symm]

  · simp [add_comm]
  · intro k h_k_in_range ⟨h_k_not_0, h_k_less_than_p⟩
    have h_k_leq_p_minus_1 : k <= p -1 := by
      have := Finset.mem_range.mp h_k_in_range
      omega
    have h_p_divides_p_choose_k : p ∣ p.choose k := lemma_3_4_i p k hp.out ⟨by omega, h_k_leq_p_minus_1⟩

    have hzero : (p.choose k : Polynomial (ZMod p)) = 0 :=
          (CharP.cast_eq_zero_iff (Polynomial (ZMod p)) p _).mpr h_p_divides_p_choose_k
    rw [hzero, mul_zero]


lemma equation_3_point_2 ( n : ℕ):
(1 + Polynomial.X : Polynomial (ZMod p)) ^ ( p^n) = 1 + Polynomial.X ^ (p^n)
:=  by
  induction n with
  | zero => simp
  | succ k inductive_h =>
    rw [pow_succ p k, pow_mul, inductive_h] -- rearranging so we have (1 + X ^ (p^k)) ^p
    have h := congrArg (fun f => Polynomial.comp f -- plug  X ^ (p^k) into X in 3.1
    (Polynomial.X ^ (p ^ k))) (equation_3_point_1 (p := p))
    simp only [Polynomial.add_comp, Polynomial.one_comp,
    Polynomial.X_comp, Polynomial.pow_comp] at h    -- at this point we have (1 + X^(p^k))^p = 1 + (X^(p^k))^p
    rw [h, ← pow_mul]


lemma lemma_3_4_ii (n m : Nat)
(h2: (Nat.gcd m p) = 1)
:

(Nat.choose (m * p ^ n) (p ^ n)) ≡ m [MOD p] := by


  sorry

lemma card_X_congruent_to_m_mod_p (G:Type) [Group G][Finite G]
(hmp: (Nat.gcd m p) = 1)
 (hG: Nat.card G = m * p ^ n) :
 Nat.card (X G p n) ≡ m [MOD p] := by

    have h1 := card_X_equals_binomial G hG
    have h2 := lemma_3_4_ii n m hmp
    exact h1 ▸ h2

lemma p_does_not_divide_X (G: Type)[Group G] [Finite G]
(p n : Nat)
:  ¬ (p ∣ Nat.card (X G p n)) := by

  sorry
