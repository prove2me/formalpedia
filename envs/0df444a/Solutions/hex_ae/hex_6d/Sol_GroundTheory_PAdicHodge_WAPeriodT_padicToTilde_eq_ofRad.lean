-- Prove2me | solution 1 for GroundTheory.PAdicHodge.WAPeriodT.padicToTilde_eq_ofRad
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-19T00:07:40.754955+00:00
-- url     : https://prove2.me/submissions/20324d86-7adb-48ba-b65d-07942157c486

import Mathlib
import Definitions.hex_23.hex_1e.Def_GroundTheory_PAdicHodge_WAEval
import Definitions.hex_70.hex_37.Def_GroundTheory_PAdicHodge_WACommonKappa
import Definitions.hex_e3.hex_18.Def_GroundTheory_PAdicHodge_BdRTGalois
import Definitions.hex_f6.hex_b9.Def_GroundTheory_PAdicHodge_BCrisPlusInvariants
import Definitions.hex_ac.hex_4f.Def_GroundTheory_PAdicHodge_WAPeriodT
import Theorems.hex_9a.hex_9d.Thm_GroundTheory_PAdicHodge_IsAdicSum_congr
import Theorems.hex_7e.hex_ad.Thm_GroundTheory_PAdicHodge_TeichLift_ofAll_congr
import Theorems.hex_b6.hex_b1.Thm_GroundTheory_PAdicHodge_TeichLift_tildeOf_eq
import Theorems.hex_11.hex_6d.Thm_GroundTheory_PAdicHodge_WAEval_awayToExt_eq_ofAll
import Theorems.hex_a7.hex_06.Thm_GroundTheory_PAdicHodge_WittTilt_toB_wittFpbarToAway
import Theorems.hex_10.hex_b4.Thm_GroundTheory_PAdicHodge_WittTilt_wittFpbarToTilde_eq_tildeOf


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
theorem _root_.solution (q : ℚ_[p]) (ρ : Set.Ioo (0 : ℝ) 1) :
    padicToTilde p q = (𝓣).ofRad ρ (awayToExt p ρ (wittFpbarToAway p (padicToWFrac p q))) := by
  rw [padicToTilde, RingHom.comp_apply, wittFpbarToTilde_eq_tildeOf, TeichLift.tildeOf_eq _ _ ρ,
    awayToExt_eq_ofAll]
  congr 1
  exact (𝓣).ofAll_congr _ _ (toB_wittFpbarToAway _).symm ρ
end GroundTheory.PAdicHodge.WAPeriodT
