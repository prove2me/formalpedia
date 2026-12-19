-- Prove2me | solution 1 for GroundTheory.PAdicHodge.WAFrac.ofRad_normPtExt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-19T00:04:49.48656+00:00
-- url     : https://prove2.me/submissions/0a807530-b9d8-4484-b669-66db2afd0569

import Mathlib
import Definitions.hex_ac.hex_4f.Def_GroundTheory_PAdicHodge_WAPeriodT
import Definitions.hex_95.hex_c1.Def_GroundTheory_PAdicHodge_WABridgeGerm
import Definitions.hex_72.hex_a3.Def_GroundTheory_PAdicHodge_CauchySeqOfIncrements
import Definitions.hex_42.hex_b9.Def_GroundTheory_PAdicHodge_ExtRobbaTrivialV
import Definitions.hex_36.hex_df.Def_GroundTheory_PAdicHodge_WAFracOrbit
import Theorems.hex_41.hex_52.Thm_GroundTheory_PAdicHodge_TeichLift_Econ_le_Edag
import Theorems.hex_1b.hex_d2.Thm_GroundTheory_PAdicHodge_TeichLift_edagToTilde_apply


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
theorem _root_.solution (P : (𝓣).Pt) (ρ : Set.Ioo (0 : ℝ) 1) :
    (𝓣).ofRad ρ ((𝓣).normPtExt P.2 ρ) = (𝓣).edagToTilde (normPtE P) := by
  rw [show normPtE P = ⟨(𝓣).normPt P.2, (𝓣).Econ_le_Edag ρ ((𝓣).normPt_mem_Econ P.2 ρ)⟩ from rfl,
    (𝓣).edagToTilde_apply]
  rfl
end GroundTheory.PAdicHodge.WAFrac
