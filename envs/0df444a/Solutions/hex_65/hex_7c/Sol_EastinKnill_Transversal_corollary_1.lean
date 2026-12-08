-- Prove2me | solution 1 for EastinKnill.Transversal.corollary_1
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @sattath
-- created : 2026-12-08T07:22:14.146715+00:00
-- url     : https://prove2.me/submissions/5c5457ce-c21b-4979-b32b-792c649db552
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

-- Proved automatically by prove2me-at-weekly-reset (https://github.com/sattath/prove2me-at-weekly-reset), an unattended Claude Code agent.
import Mathlib
import Definitions.hex_1f.hex_84.Def_EastinKnill_Transversal_Setting
import Theorems.hex_a6.hex_b5.Thm_EastinKnill_Transversal_theorem_1

open scoped Matrix
open EastinKnill.Transversal

section
variable {β ι : Type*} [Fintype β] [DecidableEq β] [Fintype ι] [DecidableEq ι]
    {α : β → ι → Type*} [∀ b j, Fintype (α b j)] [∀ b j, DecidableEq (α b j)]

lemma blockCode_mul (M N : ∀ b, Matrix (∀ j, α b j) (∀ j, α b j) ℂ) :
    blockCode α M * blockCode α N = blockCode α (fun b => M b * N b) := by
  ext x y
  simp only [blockCode, Matrix.mul_apply, Matrix.of_apply]
  rw [Finset.prod_univ_sum]
  simp_rw [← Finset.prod_mul_distrib]
  symm
  refine Fintype.sum_equiv (Equiv.piComm (fun b j => α b j)) _ _ ?_
  intro W
  rfl

lemma localOp_apply' {κ : Type*} [Fintype κ] [DecidableEq κ] {γ : κ → Type*} [∀ k, Fintype (γ k)]
    [∀ k, DecidableEq (γ k)] (j : κ) (E : Matrix (γ j) (γ j) ℂ) (z w : ∀ k, γ k) :
    localOp γ j E z w = E (z j) (w j) *
      ∏ k ∈ Finset.univ.erase j, (1 : Matrix (γ k) (γ k) ℂ) (z k) (w k) := by
  unfold localOp prodOp
  rw [Matrix.of_apply, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)]
  simp only [Function.update_self]
  congr 1
  apply Finset.prod_congr rfl
  intro k hk
  rw [Function.update_of_ne (Finset.ne_of_mem_erase hk)]

lemma localOp_linear {κ : Type*} [Fintype κ] [DecidableEq κ] {γ : κ → Type*} [∀ k, Fintype (γ k)]
    [∀ k, DecidableEq (γ k)] (j : κ) (E : Matrix (γ j) (γ j) ℂ) :
    localOp γ j E = ∑ u, ∑ v, E u v • localOp γ j (Matrix.single u v 1) := by
  ext z w
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, localOp_apply']
  simp only [← mul_assoc, ← Finset.sum_mul]
  congr 1
  simp [Matrix.single_apply, ite_and, Finset.sum_ite_eq', Finset.sum_ite_eq]

lemma localOp_single_block (j : ι) (u v : ∀ b, α b j) :
    localOp (fun j => ∀ b, α b j) j (Matrix.single u v 1) =
      blockCode α (fun b => localOp (α b) j (Matrix.single (u b) (v b) 1)) := by
  ext z w
  simp only [blockCode, Matrix.of_apply, localOp, prodOp]
  rw [Finset.prod_comm]
  apply Finset.prod_congr rfl
  intro k _
  by_cases hk : k = j
  · subst hk
    simp only [Function.update_self, Matrix.single_apply]
    rw [Finset.prod_boole]
    simp [funext_iff, forall_and]
  · simp only [Function.update_of_ne hk, Matrix.one_apply]
    rw [Finset.prod_boole]
    simp [funext_iff]


lemma blockCode_smul (c : β → ℂ) (M : ∀ b, Matrix (∀ j, α b j) (∀ j, α b j) ℂ) :
    blockCode α (fun b => c b • M b) = (∏ b, c b) • blockCode α M := by
  ext x y
  simp [blockCode, Finset.prod_mul_distrib]

lemma blockCode_isCodeProjector (P : ∀ b, Matrix (∀ j, α b j) (∀ j, α b j) ℂ)
    (hP : ∀ b, IsCodeProjector (P b)) : IsCodeProjector (blockCode α P) := by
  refine ⟨?_, ?_⟩
  · ext x y
    simp only [Matrix.conjTranspose_apply, blockCode, Matrix.of_apply]
    rw [star_prod]
    apply Finset.prod_congr rfl
    intro b _
    exact (hP b).1.apply _ _
  · rw [blockCode_mul]
    congr 1
    funext b
    exact (hP b).2

lemma blockCode_detecting (P : ∀ b, Matrix (∀ j, α b j) (∀ j, α b j) ℂ)
    (hdet : ∀ b, IsLocalErrorDetecting (P b)) :
    IsLocalErrorDetecting (α := fun j => ∀ b, α b j) (blockCode α P) := by
  intro j E
  change Matrix (∀ b, α b j) (∀ b, α b j) ℂ at E
  choose c hc using fun b (u v : α b j) => hdet b j (Matrix.single u v 1)
  refine ⟨∑ u, ∑ v, E u v * ∏ b, c b (u b) (v b), ?_⟩
  rw [localOp_linear (γ := fun j => ∀ b, α b j) j E]
  simp only [Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul]
  rw [Finset.sum_smul]
  apply Finset.sum_congr rfl
  intro u _
  rw [Finset.sum_smul]
  apply Finset.sum_congr rfl
  intro v _
  rw [localOp_single_block, blockCode_mul, blockCode_mul]
  have : (fun b => P b * localOp (α b) j (Matrix.single (u b) (v b) 1) * P b) =
      fun b => c b (u b) (v b) • P b := by
    funext b; exact hc b (u b) (v b)
  rw [this, blockCode_smul, smul_smul]

end

theorem solution {β ι : Type*} [Fintype β] [DecidableEq β] [Fintype ι] [DecidableEq ι]
    {α : β → ι → Type*} [∀ b j, Fintype (α b j)] [∀ b j, DecidableEq (α b j)]
    (P : ∀ b, Matrix (∀ j, α b j) (∀ j, α b j) ℂ)
    (hP : ∀ b, IsCodeProjector (P b)) (hdet : ∀ b, IsLocalErrorDetecting (P b))
    (hnt : 2 ≤ (blockCode α P).rank) :
    ¬ IsUniversal (blockCode α P)
      (logicalProductUnitaries (fun j => ∀ b, α b j) (blockCode α P)) :=
  EastinKnill.Transversal.theorem_1 (α := fun j => ∀ b, α b j) (blockCode α P)
    (blockCode_isCodeProjector P hP) (blockCode_detecting P hdet) hnt
