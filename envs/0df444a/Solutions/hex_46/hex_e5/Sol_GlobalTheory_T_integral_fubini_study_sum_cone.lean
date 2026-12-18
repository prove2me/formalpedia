-- Prove2me | solution 1 for GlobalTheory.T.integral_fubini_study_sum_cone
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-18T04:52:56.826185+00:00
-- url     : https://prove2.me/submissions/47f1baf4-a6cf-4a22-97ea-2751988554f2

import Mathlib
import Definitions.hex_3d.hex_49.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_IntegralFubiniStudySumCone
import Definitions.hex_5a.hex_fd.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_IsSigmaCompactConeInter
import Definitions.hex_e7.hex_e3.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_CroftonFormulaFibreSumStatement
import Definitions.hex_ee.hex_b6.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_AeFibrePointsCardEqDegreeStatement
import Definitions.hex_00.hex_f5.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_GaussianMatrixMeasurePosFiniteStatement
import Definitions.hex_18.hex_56.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_LogGapMeasurableScaleStableStatement
import Definitions.hex_7b.hex_4e.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_FubiniStudyLogLeLogNormStatement
import Definitions.hex_ed.hex_fb.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_ConeBallLogGapIntegralStatement
import Definitions.hex_ec.hex_d4.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_IntegralFubiniStudySumConeStatement
import Theorems.hex_72.hex_63.Thm_GlobalTheory_CompanionTheory_Ar_Short_Crofton_fsSum_crofton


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
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (n e δ : ℕ) (h : HermNorm n) (W : Ideal (MvPolynomial (Fin n) ℂ))
  (f : MvPolynomial (Fin (e + 1) × Fin n) ℂ) (u : Fin n → ℂ),
  IsProjPrime W → IsChowForm W (e + 1) f → IsMultiHomog δ f → linForm u ∉ W →
    Integrable (fsSum h u (coneSet h W)) (gaussM (e + 1) n) ∧
      ∫ π, fsSum h u (coneSet h W) π ∂(gaussM (e + 1) n) =
        (gaussM (e + 1) n Set.univ).toReal * coneIntegral h W e (fsLog h u) := by
  first | exact @GlobalTheory.CompanionTheory.Ar.Short.Crofton.fsSum_crofton | exact GlobalTheory.CompanionTheory.Ar.Short.Crofton.fsSum_crofton | (intros; apply GlobalTheory.CompanionTheory.Ar.Short.Crofton.fsSum_crofton <;> assumption)
end _root_.GlobalTheory.T
