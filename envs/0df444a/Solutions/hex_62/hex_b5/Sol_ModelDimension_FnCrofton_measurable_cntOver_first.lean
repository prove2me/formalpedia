-- Prove2me | solution 1 for ModelDimension.FnCrofton.measurable_cntOver_first
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T05:30:30.137036+00:00
-- url     : https://prove2.me/submissions/d7363cc6-0060-4c3d-afbd-3452e3d08391

import Mathlib
import Definitions.hex_c2.hex_f4.Def_GroundTheory_HeightsAndTheta_Heights_ArithmeticBezout_PConeIntegralMass
import Definitions.hex_5a.hex_fd.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_IsSigmaCompactConeInter
import Definitions.hex_a5.hex_86.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_CroftonFormulaOpenConeStatement
import Definitions.hex_05.hex_20.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_RandomSetSumExpectationStatement
import Definitions.hex_98.hex_27.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_MeasurableFibreCountOverStatement
import Definitions.hex_eb.hex_12.Def_Development_WeilBound_CoreStatements_CommonZeroEvaluation_CroftonFormulaFibreSum
import Theorems.hex_36.hex_1a.Thm_GlobalTheory_T_measurable_fibre_count_over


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
open ModelDimension ModelDimension.FnCrofton
namespace ModelDimension.FnCrofton
theorem _root_.solution {n e : ℕ} {S : Set (EuclideanSpace ℂ (Fin n))} (hS : IsSigmaCompact S) :
    Measurable fun π : Fin (e + 1) → Fin n → ℂ => cntOver S π (firstCoordVec (e + 1)) := by
  have H := GlobalTheory.T.measurable_fibre_count_over n (e + 1) S hS
  have H2 := H.comp (measurable_id.prodMk (measurable_const (a := firstCoordVec (e + 1))))
  exact H2
end ModelDimension.FnCrofton
