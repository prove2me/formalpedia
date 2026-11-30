-- Prove2me | solution 1 for GlobalTheory.T.sum_roundedSizes_le_height
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T16:17:09.2308+00:00
-- url     : https://prove2.me/submissions/c4e8391c-efb1-49ae-a2d1-aa41ef223749

import Mathlib
import Definitions.hex_8b.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_RoundedSizesSumLePageHeight
import Definitions.hex_a8.hex_32.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_Alternates
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_50.hex_24.Def_Formalism_FrobeniusOrbits_HostCorollaries
import Definitions.hex_bc.hex_23.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_RoundedSizesSumLeParametersPageHeightStatement
import Theorems.hex_6a.hex_37.Thm_GlobalTheory_HTW_bHat_add_etaHat_add_sHat_le_hPage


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
theorem _root_.solution : ∀ {D : D7} (L : SizeData₂ D) (C : ℝ), Roomy L C → (bHat L : ℝ) + (etaHat L : ℝ) + (sHat L : ℝ) ≤ hPage L := by
  first | exact @GlobalTheory.HTW.bHat_add_etaHat_add_sHat_le_hPage | exact GlobalTheory.HTW.bHat_add_etaHat_add_sHat_le_hPage | (intros; apply GlobalTheory.HTW.bHat_add_etaHat_add_sHat_le_hPage <;> assumption)
end _root_.GlobalTheory.T
