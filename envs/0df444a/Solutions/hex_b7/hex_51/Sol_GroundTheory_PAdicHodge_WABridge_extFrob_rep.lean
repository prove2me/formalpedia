-- Prove2me | solution 1 for GroundTheory.PAdicHodge.WABridge.extFrob_rep
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T20:20:21.36492+00:00
-- url     : https://prove2.me/submissions/fa8d763f-cd06-455c-a91c-46cbe9b568a4

import Mathlib
import Definitions.hex_a4.hex_88.Def_GroundTheory_PAdicHodge_WABridgeCris
import Definitions.hex_95.hex_c1.Def_GroundTheory_PAdicHodge_WABridgeGerm
import Theorems.hex_54.hex_0c.Thm_GroundTheory_PAdicHodge_WABridge_ainfTilde_eq
import Theorems.hex_90.hex_20.Thm_GroundTheory_PAdicHodge_WABridge_ofRad_rep
import Theorems.hex_6e.hex_85.Thm_GroundTheory_PAdicHodge_DMTeich_IsInt_frob
import Theorems.hex_b6.hex_6f.Thm_GroundTheory_PAdicHodge_TeichLift_HasSum_extFrob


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
variable {m : ℕ} (C : Matrix (Fin m) (Fin m) (AInf ℂ_[p] p))
  {y : Fin m → (teichLift ℂ_[p] p).RobbaTilde}
  (hy : ∀ i, (frob ℂ_[p] p).tildeFrob (y i) =
    ∑ j, (p : (teichLift ℂ_[p] p).RobbaTilde) * ainfTilde p (C i j) * y j)
  (ha : ∀ i, y i ∈ allRad p)
include hy
namespace GroundTheory.PAdicHodge.WABridge
theorem _root_.solution (i : Fin m) (σ : Set.Ioo (0 : ℝ) 1) :
    (frob ℂ_[p] p).extFrob σ (rep (ha i) σ) = ∑ j, (p : (𝓣).RobbaExt ((frob ℂ_[p] p).powRadius σ)) *
      awayToExt p ((frob ℂ_[p] p).powRadius σ) (algebraMap _ 𝔸 (C i j)) *
        rep (ha j) ((frob ℂ_[p] p).powRadius σ) := by
  apply (𝓣).ofRad_injective
  rw [← (frob ℂ_[p] p).tildeFrob_ofRad, ofRad_rep, hy i, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_mul, map_mul, map_natCast, ofRad_rep, ← ainfTilde_eq]
end GroundTheory.PAdicHodge.WABridge
