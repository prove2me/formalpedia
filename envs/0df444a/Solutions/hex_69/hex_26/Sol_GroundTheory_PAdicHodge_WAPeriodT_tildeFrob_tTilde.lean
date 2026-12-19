-- Prove2me | solution 1 for GroundTheory.PAdicHodge.WAPeriodT.tildeFrob_tTilde
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-19T00:31:44.436554+00:00
-- url     : https://prove2.me/submissions/a4bb68a2-0b45-4dd1-a216-c1f74e456333

import Mathlib
import Definitions.hex_23.hex_1e.Def_GroundTheory_PAdicHodge_WAEval
import Definitions.hex_70.hex_37.Def_GroundTheory_PAdicHodge_WACommonKappa
import Definitions.hex_e3.hex_18.Def_GroundTheory_PAdicHodge_BdRTGalois
import Definitions.hex_f6.hex_b9.Def_GroundTheory_PAdicHodge_BCrisPlusInvariants
import Definitions.hex_ac.hex_4f.Def_GroundTheory_PAdicHodge_WAPeriodT
import Theorems.hex_05.hex_29.Thm_GroundTheory_PAdicHodge_WAPeriodT_ofRad_tTildeExt
import Theorems.hex_a7.hex_6e.Thm_GroundTheory_PAdicHodge_WAPeriodT_iota_tTildeExt
import Theorems.hex_c4.hex_fe.Thm_GroundTheory_PAdicHodge_WAPeriodT_iota_extFrob_tTildeExt
import Theorems.hex_03.hex_3f.Thm_GroundTheory_PAdicHodge_ACris_iota_injective
import Theorems.hex_6e.hex_85.Thm_GroundTheory_PAdicHodge_DMTeich_IsInt_frob
import Theorems.hex_b6.hex_6f.Thm_GroundTheory_PAdicHodge_TeichLift_HasSum_extFrob
import Theorems.hex_1a.hex_21.Thm_GroundTheory_PAdicHodge_WAEval_iota_injective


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
variable {ε : PreTilt (normInteger ℂ_[p]) p} (hε : PreTilt.untilt ε = 1)
  (hζ : PreTilt.untilt ((_root_.frobeniusEquiv (PreTilt (normInteger ℂ_[p]) p) p).symm ε) ≠ 1)
include hε hζ
namespace GroundTheory.PAdicHodge.WAPeriodT
theorem _root_.solution : (frob ℂ_[p] p).tildeFrob (tTilde p ε) = p * tTilde p ε := by
  set ρ := (frob ℂ_[p] p).rootRadius (rhoMid p) with hρdef
  have hρ : (p : ℝ)⁻¹ < ((frob ℂ_[p] p).powRadius ρ : ℝ) := by
    rw [hρdef, (frob ℂ_[p] p).powRadius_rootRadius]; exact inv_p_lt_rhoMid
  have h : (frob ℂ_[p] p).extFrob ρ (tTildeExt p ε ρ) =
      p * tTildeExt p ε ((frob ℂ_[p] p).powRadius ρ) := by
    apply iota_injective hρ
    rw [iota_extFrob_tTildeExt hε hζ hρ, map_mul, map_natCast, iota_tTildeExt hε hζ hρ]
  rw [← ofRad_tTildeExt hε hζ ρ, TeichLift.TeichFrob.tildeFrob_ofRad, h, map_mul, map_natCast,
    ofRad_tTildeExt hε hζ, ofRad_tTildeExt hε hζ]
end GroundTheory.PAdicHodge.WAPeriodT
