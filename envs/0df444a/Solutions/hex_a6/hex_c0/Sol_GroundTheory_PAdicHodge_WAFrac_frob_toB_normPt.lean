-- Prove2me | solution 1 for GroundTheory.PAdicHodge.WAFrac.frob_toB_normPt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-19T00:13:48.46936+00:00
-- url     : https://prove2.me/submissions/0520b46c-c46d-4c26-a384-ae600d3898c4

import Mathlib
import Definitions.hex_ac.hex_4f.Def_GroundTheory_PAdicHodge_WAPeriodT
import Definitions.hex_95.hex_c1.Def_GroundTheory_PAdicHodge_WABridgeGerm
import Definitions.hex_72.hex_a3.Def_GroundTheory_PAdicHodge_CauchySeqOfIncrements
import Definitions.hex_42.hex_b9.Def_GroundTheory_PAdicHodge_ExtRobbaTrivialV
import Definitions.hex_36.hex_df.Def_GroundTheory_PAdicHodge_WAFracOrbit
import Theorems.hex_38.hex_19.Thm_GroundTheory_PAdicHodge_TeichLift_map_normPt
import Theorems.hex_5a.hex_5a.Thm_P2M_GroundTheory_PAdicHodge_WAFrac_frob___teich_5a59b4932da2
import Theorems.hex_e6.hex_0b.Thm_GroundTheory_PAdicHodge_WAFrac_frob_red
import Theorems.hex_50.hex_2d.Thm_P2M_GroundTheory_PAdicHodge_WAFrac_frob_____47cb30e91ca4
import Theorems.hex_6e.hex_85.Thm_GroundTheory_PAdicHodge_DMTeich_IsInt_frob
import Theorems.hex_d7.hex_e7.Thm_GroundTheory_PAdicHodge_WittTilt_toB_algebraMap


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
open GroundTheory.PAdicHodge.WAFrac
open _root_.WittVector WittTilt PhiGamma TeichLift UniformSpace WAEval WAPeriodT WABridge Filter
  Topology
variable {p : ℕ} [hp : Fact p.Prime]
local notation "𝓣" => teichLift ℂ_[p] p
local notation "𝒪♭" => PreTilt (normInteger ℂ_[p]) p
namespace GroundTheory.PAdicHodge.WAFrac
theorem _root_.solution (P : (𝓣).Pt) :
    (frob ℂ_[p] p).toB ((𝓣).normPt P.2) = (𝓣).normPt (frobPt P).2 :=
  (𝓣).map_normPt ((frob ℂ_[p] p).φ : WC p →+* WC p) (fun c => c ^ p) frob_red frob_φ_π frob_φ_teich
    ((frob ℂ_[p] p).toB : (𝓣).B →+* (𝓣).B) (fun x => (frob ℂ_[p] p).toB_algebraMap x) P.2 (frobPt P).2
    rfl
end GroundTheory.PAdicHodge.WAFrac
