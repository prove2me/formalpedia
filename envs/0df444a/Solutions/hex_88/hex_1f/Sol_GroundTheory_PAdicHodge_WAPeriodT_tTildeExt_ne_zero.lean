-- Prove2me | solution 1 for GroundTheory.PAdicHodge.WAPeriodT.tTildeExt_ne_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-19T00:31:01.07581+00:00
-- url     : https://prove2.me/submissions/571e9335-1268-4c80-99db-4d211f56b2af

import Mathlib
import Definitions.hex_23.hex_1e.Def_GroundTheory_PAdicHodge_WAEval
import Definitions.hex_70.hex_37.Def_GroundTheory_PAdicHodge_WACommonKappa
import Definitions.hex_e3.hex_18.Def_GroundTheory_PAdicHodge_BdRTGalois
import Definitions.hex_f6.hex_b9.Def_GroundTheory_PAdicHodge_BCrisPlusInvariants
import Definitions.hex_ac.hex_4f.Def_GroundTheory_PAdicHodge_WAPeriodT
import Theorems.hex_05.hex_29.Thm_GroundTheory_PAdicHodge_WAPeriodT_ofRad_tTildeExt
import Theorems.hex_a7.hex_6e.Thm_GroundTheory_PAdicHodge_WAPeriodT_iota_tTildeExt
import Theorems.hex_bf.hex_7c.Thm_GroundTheory_PAdicHodge_fontaineT_ne_zero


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
theorem _root_.solution (ρ : Set.Ioo (0 : ℝ) 1) : tTildeExt p ε ρ ≠ 0 := by
  intro h
  have h1 := iota_tTildeExt hε hζ (ρ := rhoMid p) inv_p_lt_rhoMid
  have h2 : tTildeExt p ε (rhoMid p) = 0 := by
    apply (𝓣).ofRad_injective (rhoMid p)
    rw [ofRad_tTildeExt hε hζ, ← ofRad_tTildeExt hε hζ ρ, h, map_zero, map_zero]
  rw [h2, map_zero] at h1
  exact fontaineT_ne_zero hε hζ h1.symm
end GroundTheory.PAdicHodge.WAPeriodT
