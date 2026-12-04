-- Prove2me | solution 1 for GroundTheory.PAdicHodge.WABridge.ofRad_rep
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T18:43:21.008239+00:00
-- url     : https://prove2.me/submissions/6625ef08-6084-4882-b0dd-bed751858734

import Mathlib
import Definitions.hex_a4.hex_88.Def_GroundTheory_PAdicHodge_WABridgeCris
import Definitions.hex_95.hex_c1.Def_GroundTheory_PAdicHodge_WABridgeGerm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.PAdicHodge
open GroundTheory.PAdicHodge.WABridge
open _root_.WittVector WittTilt WAEval TeichLift PhiGamma
variable {p : ℕ} [hp : Fact p.Prime]
local notation "𝓣" => teichLift ℂ_[p] p
local notation "𝔸" => Localization.Away (p : AInf ℂ_[p] p)
namespace GroundTheory.PAdicHodge.WABridge
theorem _root_.solution {x : (𝓣).RobbaTilde} (hx : x ∈ allRad p) (ρ : Set.Ioo (0 : ℝ) 1) :
    (𝓣).ofRad ρ (rep hx ρ) = x :=
  (mem_allRad.1 hx ρ).choose_spec
end GroundTheory.PAdicHodge.WABridge
