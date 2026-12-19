-- Prove2me | solution 1 for P2M_GroundTheory_PAdicHodge_WAFrac__Ext_extFrobSymm_7c376046003a
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-19T00:04:53.524413+00:00
-- url     : https://prove2.me/submissions/36d372b7-ef6d-4749-b1a3-cc869adab289

import Mathlib
import Definitions.hex_ac.hex_4f.Def_GroundTheory_PAdicHodge_WAPeriodT
import Definitions.hex_95.hex_c1.Def_GroundTheory_PAdicHodge_WABridgeGerm
import Definitions.hex_72.hex_a3.Def_GroundTheory_PAdicHodge_CauchySeqOfIncrements
import Definitions.hex_42.hex_b9.Def_GroundTheory_PAdicHodge_ExtRobbaTrivialV
import Definitions.hex_36.hex_df.Def_GroundTheory_PAdicHodge_WAFracOrbit
import Theorems.hex_6e.hex_85.Thm_GroundTheory_PAdicHodge_DMTeich_IsInt_frob
import Theorems.hex_9a.hex_9d.Thm_GroundTheory_PAdicHodge_IsAdicSum_congr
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
theorem _root_.solution (Q : (𝓣).Pt) (τ : Set.Ioo (0 : ℝ) 1) :
    (frob ℂ_[p] p).extFrobSymm τ ((𝓣).ξExt (frobPt Q).1 τ) =
      (𝓣).ξExt Q.1 ((frob ℂ_[p] p).rootRadius τ) := by
  rw [ξExt, (frob ℂ_[p] p).extFrobSymm_coe, ξExt]
  congr 1
  apply Subtype.ext
  rw [(frob ℂ_[p] p).coe_econFrobSymm]
  show (frob ℂ_[p] p).toB.symm (algebraMap _ _ ((frob ℂ_[p] p).φ Q.1)) = algebraMap _ _ (Q.1 : WC p)
  rw [RingEquiv.symm_apply_eq, (frob ℂ_[p] p).toB_algebraMap]
end GroundTheory.PAdicHodge.WAFrac
