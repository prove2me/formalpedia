-- Prove2me | solution 1 for MittenQLDPC.proposition_4
-- status  : ACCEPTED   (prove)
-- author  : @kaiyue
-- created : 2026-12-14T06:36:01.604531+00:00
-- url     : https://prove2.me/submissions/34343c5b-70a8-4494-bc38-bafd3702ba21

import Mathlib
import Definitions.hex_10.hex_72.Def_MittenQLDPC_GroupBounds

set_option autoImplicit false

open Matrix Kronecker

noncomputable section

open MittenQLDPC
open ZSZLPCodes

namespace P2M_94f86499

open scoped commutatorElement

/-- In `F₂[G]`, every element is its own additive inverse. -/
lemma add_self {G : Type*} [Group G] (x : GA G) : x + x = 0 := by
  rw [← two_smul (ZMod 2) x]
  have h2 : (2 : ZMod 2) = 0 := rfl
  rw [h2, zero_smul]

variable {G : Type*} [Group G] [Fintype G]

/-- `c σ = σ` for `c ∈ [G, G]`. -/
lemma gOf_mul_commSum {c : G} (hc : c ∈ commutator G) : gOf c * commSum G = commSum G := by
  unfold commSum
  rw [Finset.mul_sum]
  refine Finset.sum_nbij' (fun k => c * k) (fun k => c⁻¹ * k) ?_ ?_ ?_ ?_ ?_
  · intro a ha
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢
    exact Subgroup.mul_mem _ hc ha
  · intro a ha
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢
    exact Subgroup.mul_mem _ (Subgroup.inv_mem _ hc) ha
  · intro a _
    simp
  · intro a _
    simp
  · intro a _
    exact (map_mul (MonoidAlgebra.of (ZMod 2) G) c a).symm

/-- `g h σ = h g σ` for `g, h ∈ G`. -/
lemma mul_comm_commSum_of (g h : G) :
    gOf g * gOf h * commSum G = gOf h * gOf g * commSum G := by
  have hc : (g * h)⁻¹ * (h * g) ∈ commutator G := by
    have : (g * h)⁻¹ * (h * g) = ⁅h⁻¹, g⁻¹⁆ := by
      rw [commutatorElement_def]
      group
    rw [this, commutator_def]
    exact Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _)
  have key : gOf h * gOf g = gOf g * gOf h * gOf ((g * h)⁻¹ * (h * g)) := by
    rw [← map_mul, ← map_mul, ← map_mul]
    congr 1
    group
  rw [key, mul_assoc (gOf g * gOf h), gOf_mul_commSum hc]

/-- `a b σ = b a σ` for all `a, b ∈ F₂[G]`. -/
lemma mul_comm_commSum (a b : GA G) : a * b * commSum G = b * a * commSum G := by
  induction a using MonoidAlgebra.induction_on with
  | of g =>
    induction b using MonoidAlgebra.induction_on with
    | of h => exact mul_comm_commSum_of g h
    | add x y hx hy => simp only [mul_add, add_mul, hx, hy]
    | smul r x hx => simp only [mul_smul_comm, smul_mul_assoc, hx]
  | add x y hx hy => simp only [add_mul, mul_add, hx, hy]
  | smul r x hx => simp only [smul_mul_assoc, mul_smul_comm, hx]

/-- Coefficient of a product as a convolution sum. -/
lemma coeff_mul_eq_sum (x y : GA G) (g : G) :
    (x * y).coeff g = ∑ h, x.coeff (g * h⁻¹) * y.coeff h := by
  rw [MonoidAlgebra.coeff_mul_apply_right, Finsupp.sum_fintype]
  intro h
  simp

omit [Fintype G] in
/-- `wt (x y) ≤ wt x · wt y`. -/
lemma wt_mul_le (x y : GA G) : wt (x * y) ≤ wt x * wt y := by
  classical
  unfold wt
  exact (Finset.card_le_card (MonoidAlgebra.support_coeff_mul_subset x y)).trans
    Finset.card_mul_le

omit [Fintype G] in
/-- `wt (Σ_{k ∈ S} k) ≤ |S|`. -/
lemma wt_sum_gOf_le (S : Finset G) : wt (∑ k ∈ S, gOf k) ≤ S.card := by
  classical
  unfold wt
  apply Finset.card_le_card
  intro x hx
  rw [MonoidAlgebra.coeff_sum, Finsupp.mem_support_iff, Finsupp.finsetSum_apply] at hx
  by_contra hxS
  apply hx
  apply Finset.sum_eq_zero
  intro k hk
  have : k ≠ x := fun h => hxS (h ▸ hk)
  simp [this]

/-- `wt σ ≤ |[G,G]|`. -/
lemma wt_commSum_le : wt (commSum G) ≤ Nat.card (commutator G) := by
  classical
  unfold commSum
  refine (wt_sum_gOf_le _).trans (le_of_eq ?_)
  rw [Nat.card_eq_fintype_card]
  exact (Fintype.card_of_subtype _ (fun x => by simp)).symm

omit [Fintype G] in
lemma wt_zero : wt (0 : GA G) = 0 := by
  unfold wt
  simp

/-- Hamming weight of a block vector. -/
lemma hamming_blocks {ι : Type*} [Fintype ι] (U : ι → GA G) :
    hammingNorm (fun p : ι × G => (U p.1).coeff p.2) = ∑ l, wt (U l) := by
  classical
  have hsupp : ∀ p : GA G, wt p = ∑ y, if p.coeff y ≠ 0 then 1 else 0 := by
    intro p
    unfold wt
    rw [← Finset.card_filter]
    congr 1
    ext y
    simp
  unfold hammingNorm
  rw [Finset.card_filter, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl (fun l _ => ?_)
  rw [hsupp]

/-- `L(A)` applied to the block vector of `U` is the block vector of `A U`. -/
lemma matL_mulVec {ι κ : Type*} [Fintype κ] (A : Matrix ι κ (GA G)) (U : κ → GA G) :
    matL A *ᵥ (fun p : κ × G => (U p.1).coeff p.2) =
      fun p : ι × G => (∑ l, A p.1 l * U l).coeff p.2 := by
  funext p
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
  rw [MonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
  refine Finset.sum_congr rfl (fun l _ => ?_)
  rw [coeff_mul_eq_sum]
  rfl

lemma codeDistance_le {m n : Type*} [Fintype n] (H : Matrix m n (ZMod 2)) (v : n → ZMod 2)
    (hv : H *ᵥ v = 0) (hne : v ≠ 0) : codeDistance H ≤ (hammingNorm v : ℕ∞) := by
  unfold codeDistance
  exact iInf_le_of_le v (iInf_le_of_le hv (iInf_le_of_le hne le_rfl))

/-- Any nonzero `U` with `Σ_l A_l U_l = 0` bounds `d_{A_L}` by `Σ_l wt U_l`. -/
lemma dL_le_of_kernel [DecidableEq G] {m : ℕ} (A U : Fin m → GA G)
    (hker : ∑ l, A l * U l = 0) (hne : U ≠ 0) :
    dL (fun (_ : Fin 1) (l : Fin m) => A l) ≤ ((∑ l, wt (U l) : ℕ) : ℕ∞) := by
  unfold dL
  rw [← hamming_blocks U]
  apply codeDistance_le
  · rw [matL_mulVec (fun (_ : Fin 1) (l : Fin m) => A l) U]
    funext p
    simp [hker]
  · intro h0
    apply hne
    funext l
    ext y
    have := congrFun h0 (l, y)
    simpa using this

end P2M_94f86499

theorem solution {G : Type*} [Group G] [Fintype G] [DecidableEq G] {m : ℕ} (I : Fin m → Finset G) (i j : Fin m) (hij : i < j)
    (hσ : (∑ g ∈ I i, gOf g) * commSum G ≠ 0 ∨ (∑ g ∈ I j, gOf g) * commSum G ≠ 0) :
    dL (fun (_ : Fin 1) (l : Fin m) => ∑ g ∈ I l, gOf g) ≤
      (((I i).card + (I j).card) * Nat.card (commutator G) : ℕ) := by
  classical
  have hne : i ≠ j := ne_of_lt hij
  let a : Fin m → GA G := fun l => ∑ g ∈ I l, gOf g
  let U : Fin m → GA G := fun l =>
    if l = i then a j * commSum G else if l = j then a i * commSum G else 0
  have hUi : U i = a j * commSum G := by simp [U]
  have hUj : U j = a i * commSum G := by simp [U, hne.symm]
  have hU0 : ∀ l, l ≠ i ∧ l ≠ j → U l = 0 := by
    intro l hl
    simp [U, hl.1, hl.2]
  have hker : ∑ l, a l * U l = 0 := by
    rw [Fintype.sum_eq_add i j hne (fun l hl => by rw [hU0 l hl, mul_zero])]
    rw [hUi, hUj, ← mul_assoc, ← mul_assoc, P2M_94f86499.mul_comm_commSum (a i) (a j),
      P2M_94f86499.add_self]
  have hUne : U ≠ 0 := by
    intro h0
    rcases hσ with h | h
    · apply h
      have := congrFun h0 j
      rw [hUj] at this
      exact this
    · apply h
      have := congrFun h0 i
      rw [hUi] at this
      exact this
  refine (P2M_94f86499.dL_le_of_kernel a U hker hUne).trans ?_
  have hsum : ∑ l, wt (U l) = wt (U i) + wt (U j) :=
    Fintype.sum_eq_add i j hne (fun l hl => by rw [hU0 l hl]; exact P2M_94f86499.wt_zero)
  have hai : wt (a i) ≤ (I i).card := P2M_94f86499.wt_sum_gOf_le (I i)
  have haj : wt (a j) ≤ (I j).card := P2M_94f86499.wt_sum_gOf_le (I j)
  have hK := P2M_94f86499.wt_commSum_le (G := G)
  have h1 := P2M_94f86499.wt_mul_le (a j) (commSum G)
  have h2 := P2M_94f86499.wt_mul_le (a i) (commSum G)
  have : ∑ l, wt (U l) ≤ ((I i).card + (I j).card) * Nat.card (commutator G) := by
    rw [hsum, hUi, hUj]
    calc wt (a j * commSum G) + wt (a i * commSum G)
        ≤ wt (a j) * wt (commSum G) + wt (a i) * wt (commSum G) := Nat.add_le_add h1 h2
      _ ≤ (I j).card * Nat.card (commutator G) + (I i).card * Nat.card (commutator G) :=
          Nat.add_le_add (Nat.mul_le_mul haj hK) (Nat.mul_le_mul hai hK)
      _ = ((I i).card + (I j).card) * Nat.card (commutator G) := by ring
  exact_mod_cast this
