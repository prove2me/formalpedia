-- Prove2me | solution 1 for GroundTheory.PAdicHodge.WAPeriodT.res_tTildeExt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-19T00:19:12.484689+00:00
-- url     : https://prove2.me/submissions/77892982-fd3c-4374-a47f-f50db125f43f

import Mathlib
import Definitions.hex_23.hex_1e.Def_GroundTheory_PAdicHodge_WAEval
import Definitions.hex_70.hex_37.Def_GroundTheory_PAdicHodge_WACommonKappa
import Definitions.hex_e3.hex_18.Def_GroundTheory_PAdicHodge_BdRTGalois
import Definitions.hex_f6.hex_b9.Def_GroundTheory_PAdicHodge_BCrisPlusInvariants
import Definitions.hex_ac.hex_4f.Def_GroundTheory_PAdicHodge_WAPeriodT
import Theorems.hex_cc.hex_94.Thm_GroundTheory_PAdicHodge_WAPeriodT_res_logTail
import Theorems.hex_a1.hex_c8.Thm_GroundTheory_PAdicHodge_WAPeriodT_muBound_lt_one
import Theorems.hex_f0.hex_f6.Thm_GroundTheory_PAdicHodge_WAPeriodT_muBound_pos
import Theorems.hex_b7.hex_92.Thm_GroundTheory_PAdicHodge_WAPeriodT_extNorm_muA_le_bound
import Theorems.hex_d1.hex_85.Thm_GroundTheory_PAdicHodge_TeichLift_HasSum_res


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
theorem _root_.solution {ρ0 ρ1 : Set.Ioo (0 : ℝ) 1} (h : (ρ1 : ℝ) ≤ ρ0) :
    (𝓣).res h (tTildeExt p ε ρ0) = tTildeExt p ε ρ1 := by
  rw [tTildeExt, map_mul, res_awayToExt, res_logTail h (muBound_pos ε ρ0) (muBound_lt_one hε hζ ρ0)
    (extNorm_muA_le_bound ε ρ0) (muBound_pos ε ρ1) (muBound_lt_one hε hζ ρ1)
    (extNorm_muA_le_bound ε ρ1)]
  rfl
end GroundTheory.PAdicHodge.WAPeriodT
