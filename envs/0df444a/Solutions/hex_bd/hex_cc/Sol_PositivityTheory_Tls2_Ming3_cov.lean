-- Prove2me | solution 1 for PositivityTheory.Tls2.Ming3.cov
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T17:48:33.45414+00:00
-- url     : https://prove2.me/submissions/63a6a795-a01a-47a2-9818-ce3a9ce28887

import Definitions.hex_32.hex_e4.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_GermIntegrals_StepSt
import Definitions.hex_2b.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LinearChangeOfVariablesLocalFieldMatrix
import Definitions.hex_c6.hex_cf.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_GermIntegrals_Imports
import Theorems.hex_a7.hex_b1.Thm_GlobalTheory_SplitWeil_integral_comp_mul_mul_volM


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.ThetaGL ValuativeRel PositivityTheory.Tls2.Ming3
open PositivityTheory PositivityTheory.Tls2 PositivityTheory.Tls2.Ming3
namespace PositivityTheory.Tls2.Ming3
theorem _root_.solution : CovSt := by
  intro k _ _ _ _ _ _ ν hν n r h g Φ
  haveI : ν.IsAddHaarMeasure := hν.1
  rw [GlobalTheory.SplitWeil.integral_comp_mul_mul_volM ν g h Φ]
  simp only [Fintype.card_fin, Complex.real_smul]
end PositivityTheory.Tls2.Ming3
