-- Prove2me | solution 1 for GlobalTheory.LeftMulRep.leftMul_spec
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T11:30:45.174652+00:00
-- url     : https://prove2.me/submissions/b4759bfe-13f3-49a3-b0e1-b8f4114cafee

import Mathlib
import Definitions.hex_59.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ToEndDApply
import Definitions.hex_02.hex_02.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeftMulUnitaryRepresentation
import Theorems.hex_94.hex_b5.Thm_GlobalTheory_LeftMulRep_toEuclideanCLM_continuous
import Theorems.hex_b3.hex_a6.Thm_GlobalTheory_LeftMulRep_norm_toEuclideanCLM_unitary

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.LocFinIso
open GlobalTheory GlobalTheory.LeftMulRep
open Matrix
namespace GlobalTheory.LeftMulRep
theorem _root_.solution :
  ∀ (G : Type) [Group G] [TopologicalSpace G] (K : Set G) (m : ℕ) (A : G → Matrix (Fin m) (Fin m) ℂ), A 1 = 1 → (∀ k ∈ K, ∀ k' ∈ K, A (k * k') = A k * A k') → (∀ k ∈ K, A k ∈ Matrix.unitaryGroup (Fin m) ℂ) → ContinuousOn A K → leftMul A 1 = 1 ∧ (∀ k ∈ K, ∀ k' ∈ K, leftMul A (k * k') = leftMul A k * leftMul A k') ∧ (∀ k ∈ K, ∀ v, ‖leftMul A k v‖ = ‖v‖) ∧ ∀ v, ContinuousOn (fun k => leftMul A k v) K := by
  intro G _ _ K m A h1 hmul hU hc
  have hB : ∀ g, leftMul A g = toEuclideanCLM (n := Fin (m * m)) (𝕜 := ℂ)
      (reindexAlgEquiv ℂ ℂ finProdFinEquiv (kroneckerMap (· * ·) (A g) (1 : Matrix (Fin m) (Fin m) ℂ))) := fun g => rfl
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hB, h1]
    have : kroneckerMap (· * ·) (1 : Matrix (Fin m) (Fin m) ℂ) (1 : Matrix (Fin m) (Fin m) ℂ) = 1 :=
      Matrix.one_kronecker_one
    rw [this, map_one, map_one]
  · intro k hk k' hk'
    rw [hB, hB, hB, hmul k hk k' hk', ← map_mul, ← map_mul]
    congr 2
    have := Matrix.mul_kronecker_mul (A k) (A k') (1 : Matrix (Fin m) (Fin m) ℂ) (1 : Matrix (Fin m) (Fin m) ℂ)
    rw [Matrix.mul_one] at this
    exact this
  · intro k hk v
    apply norm_toEuclideanCLM_unitary
    have h1u : (1 : Matrix (Fin m) (Fin m) ℂ) ∈ unitary (Matrix (Fin m) (Fin m) ℂ) := one_mem _
    have hk2 := Matrix.kronecker_mem_unitary (hU k hk) h1u
    rw [reindex_apply]
    constructor
    · rw [star_eq_conjTranspose, conjTranspose_submatrix, submatrix_mul_equiv, ← star_eq_conjTranspose, hk2.1,
        submatrix_one_equiv]
    · rw [star_eq_conjTranspose, conjTranspose_submatrix, submatrix_mul_equiv, ← star_eq_conjTranspose, hk2.2,
        submatrix_one_equiv]
  · intro v
    have hev : Continuous (fun T : EuclideanSpace ℂ (Fin (m * m)) →L[ℂ] EuclideanSpace ℂ (Fin (m * m)) => T v) :=
      (ContinuousLinearMap.apply ℂ _ v).continuous
    have hk : ContinuousOn (fun k => kroneckerMap (· * ·) (A k) (1 : Matrix (Fin m) (Fin m) ℂ)) K :=
      by
        have hkc : Continuous (fun M : Matrix (Fin m) (Fin m) ℂ =>
            kroneckerMap (· * ·) M (1 : Matrix (Fin m) (Fin m) ℂ)) :=
          continuous_matrix fun i j => by
            simp only [kroneckerMap_apply]
            exact (continuous_id.matrix_elem i.1 j.1).mul continuous_const
        exact hkc.comp_continuousOn hc
    have hr := (continuous_id.matrix_reindex finProdFinEquiv finProdFinEquiv).comp_continuousOn hk
    exact hev.comp_continuousOn ((toEuclideanCLM_continuous (m * m)).comp_continuousOn hr)
end GlobalTheory.LeftMulRep
