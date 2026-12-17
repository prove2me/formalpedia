-- Prove2me | solution 1 for ModelDimension.GSph.rowN_coefRows
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T05:30:24.978312+00:00
-- url     : https://prove2.me/submissions/58878925-a2e3-416e-80e8-dd9f12770e58

import Mathlib
import Definitions.hex_f6.hex_17.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_GaussianMatrixMeasurePosFinite
import Definitions.hex_3c.hex_68.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_IsScaleStable
import Definitions.hex_9c.hex_50.Def_Development_WeilBound_CoreStatements_CommonZeroEvaluation_GaussianSphereMeanIntegral

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory.Heights₂.Heights MeasureTheory MvPolynomial Matrix GlobalTheory.CompanionTheory.Ar.Short.Crofton
open scoped ENNReal
open ModelDimension ModelDimension.GSph
noncomputable section
variable {n e : ℕ}
namespace ModelDimension.GSph
theorem _root_.solution (h : HermNorm n) (π : Fin (e + 1) → Fin n → ℂ) (i : Fin e) :
    rowN h (coefRows h π) i ^ 2 = ∑ j, ‖π i.succ j‖ ^ 2 := by
  unfold rowN HermNorm.norm
  rw [Real.sq_sqrt (Finset.sum_nonneg fun _ _ => by positivity)]
  have h1 : (h.mat *ᵥ fun j => coefRows h π (i, j)) = π i.succ := by
    have h2 : (fun j => coefRows h π (i, j)) = h.mat⁻¹ *ᵥ π i.succ := by funext j; rfl
    rw [h2, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ h.isUnit_det, Matrix.one_mulVec]
  rw [h1]
end ModelDimension.GSph
