-- Prove2me | solution 1 for GlobalTheory.T.pageWord_T2_and_J2_card_of_roomy
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T05:02:07.41413+00:00
-- url     : https://prove2.me/submissions/881ef8c8-029c-45ce-9f4a-ba148717f0e8

import Mathlib
import Definitions.hex_00.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_TwistedDualPageWordSmallJumpsCard
import Definitions.hex_a8.hex_32.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_Alternates
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_50.hex_24.Def_Formalism_FrobeniusOrbits_HostCorollaries
import Definitions.hex_cd.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_TwistedDualPageWordSmallJumpsCardStatement
import Theorems.hex_47.hex_33.Thm_GlobalTheory_HTW_twistedDualPageWord_small_jumps_card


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
theorem _root_.solution : ∀ {D : D7} (L : SizeData₂ D) (C : ℝ) (j : Fin D.R.m) (ε : ℤˣ) (τ φ : D.R.GG), Roomy L C → (pageWord L j ε τ φ).T2 ∧ ∀ i, ((pageWord L j ε τ φ).J2 i).card = D.R.r ∧ (((pageWord L j ε τ φ).J2 i).filter fun u : ℤ => |u| ≤ (etaHat L : ℤ)).card = D.R.m := by
  first | exact @GlobalTheory.HTW.twistedDualPageWord_small_jumps_card | exact GlobalTheory.HTW.twistedDualPageWord_small_jumps_card | (intros; apply GlobalTheory.HTW.twistedDualPageWord_small_jumps_card <;> assumption)
end _root_.GlobalTheory.T
