-- Prove2me | solution 1 for GroundTheory.PAdicHodge.WAFrac.fTilde_ne_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-19T00:06:49.03876+00:00
-- url     : https://prove2.me/submissions/4810b696-bd32-4da4-98ec-8c46ef870205

import Mathlib
import Definitions.hex_ac.hex_4f.Def_GroundTheory_PAdicHodge_WAPeriodT
import Definitions.hex_95.hex_c1.Def_GroundTheory_PAdicHodge_WABridgeGerm
import Definitions.hex_72.hex_a3.Def_GroundTheory_PAdicHodge_CauchySeqOfIncrements
import Definitions.hex_42.hex_b9.Def_GroundTheory_PAdicHodge_ExtRobbaTrivialV
import Definitions.hex_36.hex_df.Def_GroundTheory_PAdicHodge_WAFracOrbit
import Theorems.hex_1e.hex_f5.Thm_GroundTheory_PAdicHodge_TeichLift_InfProd_prod_ne_zero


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
theorem _root_.solution (P0 : (𝓣).Pt) : fTilde P0 ≠ 0 := fun h =>
  (fInf P0 (rhoMid p)).prod_ne_zero ((𝓣).ofRad_injective _ (h.trans (map_zero _).symm))
end GroundTheory.PAdicHodge.WAFrac
