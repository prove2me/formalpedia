-- Prove2me | solution 1 for P2M_GroundTheory_PAdicHodge_WAPeriodT_extNorm_natCast_p__ebb69ec49b39
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-19T00:04:56.935041+00:00
-- url     : https://prove2.me/submissions/9564fdb2-adb2-475d-9fe3-ab549fda39c7

import Mathlib
import Definitions.hex_23.hex_1e.Def_GroundTheory_PAdicHodge_WAEval
import Definitions.hex_70.hex_37.Def_GroundTheory_PAdicHodge_WACommonKappa
import Definitions.hex_e3.hex_18.Def_GroundTheory_PAdicHodge_BdRTGalois
import Definitions.hex_f6.hex_b9.Def_GroundTheory_PAdicHodge_BCrisPlusInvariants
import Definitions.hex_ac.hex_4f.Def_GroundTheory_PAdicHodge_WAPeriodT
import Theorems.hex_80.hex_f6.Thm_GroundTheory_PAdicHodge_WAEval_awayToExt_natCast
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
open GroundTheory.PAdicHodge.WAPeriodT
open _root_.WittVector WittTilt PhiGamma TeichLift UniformSpace Laurent WAEval Filter Topology
variable {p : ℕ} [hp : Fact p.Prime]
local notation "𝓣" => teichLift ℂ_[p] p
local notation "𝒪♭" => PreTilt (normInteger ℂ_[p]) p
local notation "𝔸" => Localization.Away (p : AInf ℂ_[p] p)
local notation "𝔹" => BDeRhamPlus (normInteger ℂ_[p]) p
local notation "𝔪" => IsLocalRing.maximalIdeal (BDeRhamPlus (normInteger ℂ_[p]) p)
namespace GroundTheory.PAdicHodge.WAPeriodT
theorem _root_.solution (ρ : Set.Ioo (0 : ℝ) 1) (σ : Set.Ioc (0 : ℝ) ρ) :
    (𝓣).extNorm ρ σ (p : (𝓣).RobbaExt ρ) = σ := by
  rw [← awayToExt_natCast, awayToExt_apply, extNorm_coe]
  show gaussNorm ((𝓣).coeffB (toB ℂ_[p] p (algebraMap _ 𝔸 (p : AInf ℂ_[p] p)))) σ = _
  rw [toB_algebraMap, coeffB_algebraMap, map_natCast (incl ℂ_[p] p)]
  exact (𝓣).gaussNorm_π (rad_pos ρ σ)
end GroundTheory.PAdicHodge.WAPeriodT
