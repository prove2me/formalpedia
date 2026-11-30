-- Prove2me | solution 1 for PositivityTheory.KB.HeightDistance.lm_mul_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T16:42:20.916668+00:00
-- url     : https://prove2.me/submissions/35409abf-d106-4109-b421-8779104e58a0

import Definitions.hex_85.hex_6e.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_ActLPos
import Definitions.hex_2a.hex_c6.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_HeightContinuity_MatrixTupleDistortionBoundOne
import Definitions.hex_ab.hex_21.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HermiteNormalForms_Detlow
import Definitions.hex_f0.hex_79.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_HeightContinuity_MatrixTupleDistortionPos
import Theorems.hex_37.hex_5d.Thm_PositivityTheory_KB_HeightDistance_lm_mono
import Theorems.hex_2a.hex_0f.Thm_PositivityTheory_KB_HeightDistance_matrixTupleDistortion_pos
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_d9.hex_9d.Thm_PositivityTheory_KB_HeightDistance_nsq_nonneg
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv


section
open NumberField Matrix UpperTheory.V.KT Filter Topology
open scoped ComplexOrder
noncomputable section
namespace PositivityTheory.KB.HeightDistance
variable {L : Type} [Field L] [NumberField L] {N : ℕ}
private theorem nsq_mulVec_le_one_add_sum_norm_sub_one_sq_mul (M : Matrix (Fin N) (Fin N) ℂ) (v : Fin N → ℂ) :
    nsq (M *ᵥ v) ≤ (1 + ∑ i, ∑ j, ‖M i j - (1 : Matrix (Fin N) (Fin N) ℂ) i j‖) ^ 2 * nsq v := by
  have hE : ∀ u : Fin N → ℂ, nsq u = ‖(WithLp.toLp 2 u : EuclideanSpace ℂ (Fin N))‖ ^ 2 := fun u => by
    rw [EuclideanSpace.norm_sq_eq]
    rfl
  have hS0 : 0 ≤ ∑ i, ∑ j, ‖M i j - (1 : Matrix (Fin N) (Fin N) ℂ) i j‖ := by positivity
  have hv : ∀ j, ‖v j‖ ≤ ‖(WithLp.toLp 2 v : EuclideanSpace ℂ (Fin N))‖ := fun j => by
    have h2 : ‖v j‖ ^ 2 ≤ ‖(WithLp.toLp 2 v : EuclideanSpace ℂ (Fin N))‖ ^ 2 := by
      rw [← hE]
      exact Finset.single_le_sum (f := fun i => ‖v i‖ ^ 2) (fun i _ => by positivity) (Finset.mem_univ j)
    exact (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 h2
  have hD : ∀ i, ‖((M - 1) *ᵥ v) i‖ ≤
      (∑ j, ‖M i j - (1 : Matrix (Fin N) (Fin N) ℂ) i j‖) * ‖(WithLp.toLp 2 v : EuclideanSpace ℂ (Fin N))‖ := fun i => by
    calc ‖((M - 1) *ᵥ v) i‖ = ‖∑ j, (M i j - (1 : Matrix (Fin N) (Fin N) ℂ) i j) * v j‖ := by
          simp only [Matrix.mulVec, dotProduct, Matrix.sub_apply]
      _ ≤ ∑ j, ‖(M i j - (1 : Matrix (Fin N) (Fin N) ℂ) i j) * v j‖ := norm_sum_le _ _
      _ ≤ ∑ j, ‖M i j - (1 : Matrix (Fin N) (Fin N) ℂ) i j‖ * ‖(WithLp.toLp 2 v : EuclideanSpace ℂ (Fin N))‖ :=
        Finset.sum_le_sum fun j _ => by
          rw [norm_mul]
          exact mul_le_mul_of_nonneg_left (hv j) (norm_nonneg _)
      _ = _ := (Finset.sum_mul _ _ _).symm
  have hDn : ‖(WithLp.toLp 2 ((M - 1) *ᵥ v) : EuclideanSpace ℂ (Fin N))‖ ≤
      (∑ i, ∑ j, ‖M i j - (1 : Matrix (Fin N) (Fin N) ℂ) i j‖) * ‖(WithLp.toLp 2 v : EuclideanSpace ℂ (Fin N))‖ := by
    rw [← sq_le_sq₀ (norm_nonneg _) (mul_nonneg hS0 (norm_nonneg _)), ← hE, mul_pow]
    calc nsq ((M - 1) *ᵥ v) = ∑ i, ‖((M - 1) *ᵥ v) i‖ ^ 2 := by
          unfold nsq
          rfl
      _ ≤ ∑ i, ((∑ j, ‖M i j - (1 : Matrix (Fin N) (Fin N) ℂ) i j‖) * ‖(WithLp.toLp 2 v : EuclideanSpace ℂ (Fin N))‖) ^ 2 :=
        Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (norm_nonneg _) (hD i) 2
      _ = (∑ i, (∑ j, ‖M i j - (1 : Matrix (Fin N) (Fin N) ℂ) i j‖) ^ 2) * ‖(WithLp.toLp 2 v : EuclideanSpace ℂ (Fin N))‖ ^ 2 := by
        rw [Finset.sum_mul]
        simp only [mul_pow]
      _ ≤ _ := mul_le_mul_of_nonneg_right
          (Finset.sum_sq_le_sq_sum_of_nonneg fun i _ => by positivity) (by positivity)
  have hMv : M *ᵥ v = v + (M - 1) *ᵥ v := by
    rw [Matrix.sub_mulVec, Matrix.one_mulVec]
    abel
  rw [hE, hE v, hMv, WithLp.toLp_add]
  have h1 := (norm_add_le (WithLp.toLp 2 v) (WithLp.toLp 2 ((M - 1) *ᵥ v))).trans (add_le_add le_rfl hDn)
  refine (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans (le_of_eq ?_)
  ring
end PositivityTheory.KB.HeightDistance
end
end

set_option autoImplicit false
open NumberField Matrix UpperTheory.V.KT Filter Topology
open scoped ComplexOrder
noncomputable section
open PositivityTheory PositivityTheory.KB PositivityTheory.KB.HeightDistance
variable {L : Type} [Field L] [NumberField L] {N : ℕ}
namespace PositivityTheory.KB.HeightDistance
theorem _root_.solution (hN : 1 ≤ N) (A B : InfinitePlace L → Matrix (Fin N) (Fin N) ℂ) :
    lm (fun w => A w * B w) ≤ dist1 A * lm B := by
  apply lm_mono hN (matrixTupleDistortion_pos A)
  intro y
  unfold tv
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun w _ => ?_
  rw [← Matrix.mulVec_mulVec]
  refine (nsq_mulVec_le_one_add_sum_norm_sub_one_sq_mul (A w) _).trans (mul_le_mul_of_nonneg_right ?_ (nsq_nonneg _))
  unfold dist1
  gcongr
  exact Finset.single_le_sum (f := fun w => ∑ i, ∑ j, ‖A w i j - (1 : Matrix (Fin N) (Fin N) ℂ) i j‖)
    (fun _ _ => by positivity) (Finset.mem_univ w)
end PositivityTheory.KB.HeightDistance
