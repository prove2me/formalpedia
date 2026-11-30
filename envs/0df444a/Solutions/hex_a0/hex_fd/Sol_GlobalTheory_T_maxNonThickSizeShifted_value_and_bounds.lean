-- Prove2me | solution 1 for GlobalTheory.T.maxNonThickSizeShifted_value_and_bounds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T01:42:20.570154+00:00
-- url     : https://prove2.me/submissions/86106683-1b01-45bc-87c6-1b040952f3e7

import Mathlib
import Definitions.hex_f2.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_MaxNonThickSizeShiftedValueAndBounds
import Definitions.hex_a8.hex_32.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_Alternates
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_50.hex_24.Def_Formalism_FrobeniusOrbits_HostCorollaries
import Definitions.hex_1d.hex_46.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_MaxNonThickSizeShiftedValueAndBoundsStatement
import Theorems.hex_a8.hex_f3.Thm_GlobalTheory_HTW_wHat_le


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.HTW Formalism.BasicNotions Formalism.FrobeniusOrbits
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {D : D7} (L : SizeData₂ D) (C : ℝ), Roomy L C → (wHat D : ℝ) = wMax D + ((D.R.t : ℝ) + 1) / 2 ∧ (wHat D : ℝ) + (L.etaSz + D.R.t + 2) ≤ 2 * L.sc.b' ∧ (wHat D : ℝ) + sHat L + etaHat L + 1 ≤ 2 * L.sc.b' := by
  first | exact @GlobalTheory.HTW.wHat_le | exact GlobalTheory.HTW.wHat_le | (intros; apply GlobalTheory.HTW.wHat_le <;> assumption)
end _root_.GlobalTheory.T
