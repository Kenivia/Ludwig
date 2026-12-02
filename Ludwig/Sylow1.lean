import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Group.Embedding
import Mathlib.Algebra.Group.Subgroup.Basic
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Set.Card
import Mathlib.Data.Set.Basic
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Int.GCD
import Mathlib.GroupTheory.GroupAction.Basic
import Ludwig.p_does_not_divide_X

#check MulAction
#check MulAction.orbit
#check MulAction.stabilizer
#check Nat.card_congr

abbrev SylowSubgroups (G: Type) [Group G] (p n : Nat ) :=
 {S: Subgroup G // Nat.card S = p ^ n}

def leftMulEquiv (G : Type) [Group G] (g : G) : G ≃ G where
  toFun := fun x => g * x
  invFun := fun x => g⁻¹ * x
  left_inv := by
    intro x
    simp
  right_inv := by
    intro x
    simp

def imageEquiv {α β : Type} (e : α ≃ β) (S : Set α) :
    S ≃ e '' S where
  toFun x := ⟨e x.1, ⟨x.1, x.2, rfl⟩⟩
  invFun y := ⟨e.symm y.1, by
    rcases y.2 with ⟨x, hx, hxy⟩
    change e x = y.1 at hxy
    rw [← hxy]
    rw [e.symm_apply_apply]
    exact hx
  ⟩
  left_inv := by
    intro x
    apply Subtype.ext
    simp
  right_inv := by
    intro y
    apply Subtype.ext
    simp

instance instMulActionX (G : Type) [Group G] (p n : Nat) :
    MulAction G (X G p n) where

  smul := fun g S =>
    ⟨(fun x : G => g * x) '' S.1, by
      (Nat.card_congr (imageEquiv (leftMulEquiv G g) S.1)).symm.trans S.2
    ⟩

  one_smul := by
    intro S
    apply Subtype.ext
    ext x
    change x ∈ (fun y : G => (1 : G) * y) '' S.1 ↔ x ∈ S.1
    simp

  mul_smul := by
    intro g h S
    apply Subtype.ext
    change (fun x : G => (g * h) * x) '' S.1 =
      (fun x : G => g * x) '' ((fun x : G => h * x) '' S.1)
    rw [Set.image_image]
    congr 1
    funext x
    simp [mul_assoc]

-- the orbit of a subset S under the left multiplication action--
def orbitOf (G : Type) [Group G] (p n : Nat)
    (S : X G p n) : Set (X G p n) :=
  {T | ∃ g : G, g • S = T}

def sylowToX (G : Type) [Group G] (p n : Nat)
    (P : SylowSubgroups G p n) : X G p n :=
  ⟨(P.1 : Set G), by
    simpa using P.2
  )

#check sylowToX

lemma sylow_smul_eq_self (G: Type) [Group G]
    (p n : Nat) (P : SylowSubgroups G p n)
    (g: G)(hg : g ∈ P.1) :
    g • sylowToX G p n P = sylowToX G p n P := by
  apply Subtype.ext
  change (fun x : G => g * x) '' (P.1 : Set G) = P.1
  ext x
  constructor
  . rintro ⟨y, hy, rfl⟩
    exact P.1.mul_mem hg hy
  . intro hx
    refine ⟨ g⁻¹ * x, P.1.mul_mem (P.1.inv_mem hg) hx, ?_⟩
    simp [mul_assoc]


lemma mem_orbitOf (G : Type) [Group G] (p n : Nat)
    (S T : X G p n) :
    T ∈ orbitOf G p n S ↔ ∃ g : G, g • S = T := by
  rfl

-- lemma X_equals_sum_of_orb_G (G: Type) [Group G] [Finite G]

noncomputable def stabiliserOf (G : Type) [Group G] [Finite G] (p n : Nat)
  (S : X G p n):
  Finset G := by
  classical
  letI := Fintype.ofFinite G
  exact Finset.univ.filter fun g => g • S = S

theorem prop_3_5_claim_1 (G: Type) [Group G] [Finite G] (p m n : Nat)
(S : (X G p n))
(S_contains_1: (1 : G) ∈ S.1)
(G_equals_pnm:  Nat.card G = m  * p ^ n)
(S_equals_pn: Nat.card S = p ^ n)
(p_does_not_divide_orbit: ¬ (p ∣ Nat.card (MulAction.orbit G S))):
S.1 = (stabiliserOf G p n S: Set G) := by

  sorry


theorem prop_3_5 (G: Type) [Group G] [Finite G] (hG: Nat.card G = m * p ^ n)
(pm_coprime : Nat.gcd p m = 1)
:
 Nat.card (SylowSubgroups G p n)  ≡ 1 [MOD p]  := by

    have h:= p_does_not_divide_X G p n
    -- X is the sum of orbit of S  Kevin
    -- claim 1 Daniel
    -- claim 2 Aryan
    -- conclusion Ed

    sorry


--
