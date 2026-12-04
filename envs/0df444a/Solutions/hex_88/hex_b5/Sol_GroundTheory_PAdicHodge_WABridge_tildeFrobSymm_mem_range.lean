-- Prove2me | solution 1 for GroundTheory.PAdicHodge.WABridge.tildeFrobSymm_mem_range
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T18:52:37.531483+00:00
-- url     : https://prove2.me/submissions/e5204c84-bf4c-4481-bc71-e51f27ca9963

import Mathlib
import Definitions.hex_a4.hex_88.Def_GroundTheory_PAdicHodge_WABridgeCris
import Definitions.hex_95.hex_c1.Def_GroundTheory_PAdicHodge_WABridgeGerm
import Theorems.hex_6e.hex_85.Thm_GroundTheory_PAdicHodge_DMTeich_IsInt_frob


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
theorem _root_.solution {τ : Set.Ioo (0 : ℝ) 1} {x : (𝓣).RobbaTilde}
    (hx : x ∈ ((𝓣).ofRad τ).range) :
    (frob ℂ_[p] p).tildeFrobSymm x ∈ ((𝓣).ofRad ((frob ℂ_[p] p).rootRadius τ)).range := by
  obtain ⟨y, rfl⟩ := hx
  exact ⟨_, ((frob ℂ_[p] p).tildeFrobSymm_ofRad τ y).symm⟩
end GroundTheory.PAdicHodge.WABridge
