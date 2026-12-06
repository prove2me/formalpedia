-- Prove2me | solution 2 for GlobalTheory.T.isOpen_offCoordinateHyperplanes
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T00:58:33.376882+00:00
-- url     : https://prove2.me/submissions/a4c86a29-dd29-44a0-9a75-92aa8c4c3ebf

import Mathlib
import Definitions.hex_47.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsOpenOffCoordinateHyperplanes
import Definitions.hex_65.hex_79.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EndValuedForm11Coeffs
import Definitions.hex_40.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsOpenOffCoordinateHyperplanesStatement
import Theorems.hex_6d.hex_f5.Thm_GlobalTheory_GoodTop_isOpen_offHyp_of_isOpen


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Filter Topology GlobalTheory GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.CxPts GlobalTheory.ChartGlue GlobalTheory.FlagBundle GlobalTheory.HermFrame GlobalTheory.GoodMetric GlobalTheory.GoodTop
open ReciprocityTheory.L2DbarEstimates (V)
open scoped ContDiff Matrix
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {n : ℕ} (S : Finset (Fin n)) (U : Set (V n)), IsOpen U → IsOpen (offHyp S U) := by
  first | exact @GlobalTheory.GoodTop.isOpen_offHyp_of_isOpen | exact GlobalTheory.GoodTop.isOpen_offHyp_of_isOpen | (intros; apply GlobalTheory.GoodTop.isOpen_offHyp_of_isOpen <;> assumption)
end _root_.GlobalTheory.T
