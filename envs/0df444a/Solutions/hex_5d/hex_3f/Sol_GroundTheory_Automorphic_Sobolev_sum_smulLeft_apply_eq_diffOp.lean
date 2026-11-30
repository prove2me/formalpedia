-- Prove2me | solution 1 for GroundTheory.Automorphic.Sobolev.sum_smulLeft_apply_eq_diffOp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T17:34:59.080556+00:00
-- url     : https://prove2.me/submissions/1743f721-a69b-4b5e-8cd1-971cba9c1b1e

import Mathlib
import Definitions.hex_bf.hex_dd.Def_GroundTheory_AutomorphicForms_PartialDifferential_EllipticSmooth
import Definitions.hex_82.hex_e9.Def_GroundTheory_AutomorphicForms_PartialDifferential_EllipticDiffOp
import Theorems.hex_90.hex_5c.Thm_GroundTheory_Automorphic_Sobolev_iteratedLineDerivOp_mdir_apply

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Automorphic GroundTheory.Automorphic.Sobolev
open TemperedDistribution MeasureTheory FourierTransform LineDeriv
open scoped SchwartzMap ENNReal ContDiff
noncomputable section
set_option linter.unusedSectionVars false
variable {n : ℕ}
namespace GroundTheory.Automorphic.Sobolev
theorem _root_.solution (A : Finset (Fin n → ℕ))
    (a : (Fin n → ℕ) → EuclideanSpace ℝ (Fin n) → ℂ)
    (b : (Fin n → ℕ) → 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) (φ : 𝓢(EuclideanSpace ℝ (Fin n), ℂ))
    {x : EuclideanSpace ℝ (Fin n)} (hb : ∀ α ∈ A, b α x = a α x) :
    (∑ α ∈ A, SchwartzMap.smulLeftCLM ℂ (b α : EuclideanSpace ℝ (Fin n) → ℂ) (∂^{mdir α} φ)) x =
      diffOp A a φ x := by
  rw [diffOp, sum_apply]
  refine Finset.sum_congr rfl fun α hα ↦ ?_
  rw [SchwartzMap.smulLeftCLM_apply_apply (b α).hasTemperateGrowth, smul_eq_mul,
    iteratedLineDerivOp_mdir_apply, hb α hα]
end GroundTheory.Automorphic.Sobolev
