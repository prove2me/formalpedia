-- Prove2me | solution 1 for GlobalTheory.T.mul_smallBounds_le_roundedSizeBound
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T02:03:41.191369+00:00
-- url     : https://prove2.me/submissions/1ddf5015-4f20-4a71-954d-59cca5039388

import Mathlib
import Definitions.hex_0d.hex_31.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_MulSmallBoundsLeRoundedSizeBound
import Definitions.hex_a8.hex_32.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_Alternates
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_50.hex_24.Def_Formalism_FrobeniusOrbits_HostCorollaries
import Definitions.hex_a7.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_MulSmallBoundsLeParametersRoundedSizeBoundStatement
import Theorems.hex_f7.hex_31.Thm_GlobalTheory_HTW_mul_small_le_bHat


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
theorem _root_.solution : ∀ {D : D7} (L : SizeData₂ D) (C C' : ℝ) (j : ℕ), Roomy L C' → 0 ≤ C → 2 * C ≤ C' → 2 * j + 2 ≤ D.host.Lw → C * ((j : ℝ) + 1) * (((wHat D + sHat L + etaHat L : ℕ) : ℝ) + 1) ≤ (bHat L : ℝ) := by
  first | exact @GlobalTheory.HTW.mul_small_le_bHat | exact GlobalTheory.HTW.mul_small_le_bHat | (intros; apply GlobalTheory.HTW.mul_small_le_bHat <;> assumption)
end _root_.GlobalTheory.T
