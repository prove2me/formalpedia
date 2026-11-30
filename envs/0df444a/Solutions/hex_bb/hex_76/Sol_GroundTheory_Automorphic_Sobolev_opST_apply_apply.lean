-- Prove2me | solution 1 for GroundTheory.Automorphic.Sobolev.opST_apply_apply
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T17:48:40.832915+00:00
-- url     : https://prove2.me/submissions/b704943d-035a-426f-8a9d-f5030345aa7f

import Mathlib
import Definitions.hex_bf.hex_dd.Def_GroundTheory_AutomorphicForms_PartialDifferential_EllipticSmooth
import Definitions.hex_82.hex_e9.Def_GroundTheory_AutomorphicForms_PartialDifferential_EllipticDiffOp
import Theorems.hex_c2.hex_10.Thm_GroundTheory_Automorphic_Sobolev_iteratedLineDerivOp_apply_apply
import Theorems.hex_e2.hex_88.Thm_GroundTheory_Automorphic_Sobolev_comp_rev_rev
import Theorems.hex_34.hex_1f.Thm_GroundTheory_Automorphic_Sobolev_SobolevSpace_toDistribution_convolutionCLM
import Theorems.hex_ae.hex_a7.Thm_GroundTheory_Automorphic_Sobolev_SobolevSpace_toDistribution_lineDerivCLM
import Theorems.hex_ea.hex_2b.Thm_GroundTheory_Automorphic_Sobolev_SobolevSpace_toDistribution_sub
import Theorems.hex_a4.hex_1b.Thm_GroundTheory_Automorphic_Sobolev_dualEquiv_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.Automorphic.Sobolev.SobolevSpace.toDistribution_convolutionCLM
attribute [local simp] GroundTheory.Automorphic.Sobolev.SobolevSpace.toDistribution_lineDerivCLM
attribute [local simp] GroundTheory.Automorphic.Sobolev.SobolevSpace.toDistribution_sub
attribute [local simp] GroundTheory.Automorphic.Sobolev.dualEquiv_apply



set_option autoImplicit false
open GroundTheory GroundTheory.Automorphic GroundTheory.Automorphic.Sobolev
open TemperedDistribution MeasureTheory FourierTransform LineDeriv
open scoped SchwartzMap ENNReal ContDiff
noncomputable section
set_option linter.unusedSectionVars false
variable {n : ℕ}
namespace GroundTheory.Automorphic.Sobolev
theorem _root_.solution (A : Finset (Fin n → ℕ)) (b : (Fin n → ℕ) → 𝓢(EuclideanSpace ℝ (Fin n), ℂ))
    (u : 𝓢'(EuclideanSpace ℝ (Fin n), ℂ)) (φ : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) :
    opST A b u φ = u (∑ α ∈ A,
      SchwartzMap.smulLeftCLM ℂ (b α : EuclideanSpace ℝ (Fin n) → ℂ) (∂^{mdir α} φ)) := by
  simp only [opST, sum_apply, smul_apply, ContinuousLinearMap.comp_apply,
    iteratedLineDerivOpCLM_apply, smulLeftCLM_apply_apply, iteratedLineDerivOp_apply_apply,
    comp_rev_rev, map_sum, smul_eq_mul]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  rw [← mul_assoc, ← pow_add, ← two_mul, pow_mul]
  norm_num
end GroundTheory.Automorphic.Sobolev
