-- Prove2me | solution 1 for GlobalTheory.T.atMostOneThick_short_orbit
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T16:10:37.989877+00:00
-- url     : https://prove2.me/submissions/9485e3b7-63f7-4eb7-8f43-d854fe21b9ec

import Mathlib
import Definitions.hex_62.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_AtMostOneThickShortOrbit
import Definitions.hex_a8.hex_32.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_Alternates
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_50.hex_24.Def_Formalism_FrobeniusOrbits_HostCorollaries
import Definitions.hex_a6.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_AtMostOneThickShortOrbitStatement
import Theorems.hex_f6.hex_dc.Thm_GlobalTheory_HTW_short_orbit_one_thick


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
theorem _root_.solution : ∀ {R : Ranks} (H : Host R) (τ φ : R.GG), orderOf φ.2 ≤ 4 * H.Lw → ∀ a b : ZMod (orderOf φ), Thick H (letter τ φ a) → Thick H (letter τ φ b) → plc (letter τ φ a) = plc (letter τ φ b) := by
  first | exact @GlobalTheory.HTW.short_orbit_one_thick | exact GlobalTheory.HTW.short_orbit_one_thick | (intros; apply GlobalTheory.HTW.short_orbit_one_thick <;> assumption)
end _root_.GlobalTheory.T
