-- Prove2me | solution 1 for GroundTheory.PAdicHodge.WAPeriodT.extNorm_awayToExt_logCoeff_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-19T00:11:57.184808+00:00
-- url     : https://prove2.me/submissions/b21472bc-3b11-4ecd-a206-c5c81d83f2d1

import Mathlib
import Definitions.hex_23.hex_1e.Def_GroundTheory_PAdicHodge_WAEval
import Definitions.hex_70.hex_37.Def_GroundTheory_PAdicHodge_WACommonKappa
import Definitions.hex_e3.hex_18.Def_GroundTheory_PAdicHodge_BdRTGalois
import Definitions.hex_f6.hex_b9.Def_GroundTheory_PAdicHodge_BCrisPlusInvariants
import Definitions.hex_ac.hex_4f.Def_GroundTheory_PAdicHodge_WAPeriodT
import Theorems.hex_68.hex_42.Thm_P2M_GroundTheory_PAdicHodge_WAPeriodT_extNorm_pow__d2bd0b7ae95e
import Theorems.hex_4c.hex_69.Thm_P2M_GroundTheory_PAdicHodge_WAPeriodT_extNorm_awayToExt_algebraMap_le__56a1b1ad86fe
import Theorems.hex_06.hex_df.Thm_GroundTheory_PAdicHodge_WAPeriodT_extNorm_awayToExt_invSelf
import Theorems.hex_21.hex_46.Thm_GroundTheory_PAdicHodge_PhiModule_UnitOrd_map_one
import Theorems.hex_08.hex_83.Thm_GroundTheory_PAdicHodge_PhiModule_UnitOrd_map_pow
import Theorems.hex_52.hex_ec.Thm_P2M_GroundTheory_PAdicHodge_TeichLift_extNorm_pow__6e85dea79c82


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
theorem _root_.solution (ρ : Set.Ioo (0 : ℝ) 1) (σ : Set.Ioc (0 : ℝ) ρ) (n : ℕ) :
    (𝓣).extNorm ρ σ (awayToExt p ρ (logCoeff p n)) ≤ (σ : ℝ)⁻¹ ^ n.factorization p := by
  rw [logCoeff, map_mul, map_mul, map_pow, map_pow, map_neg, map_one, (𝓣).extNorm_mul,
    (𝓣).extNorm_mul, extNorm_pow', extNorm_pow', (𝓣).extNorm_neg, (𝓣).extNorm_one, one_pow, one_mul,
    extNorm_awayToExt_invSelf]
  exact mul_le_of_le_one_left (by have := rad_pos ρ σ; positivity)
    (extNorm_awayToExt_algebraMap_le' ρ σ _)
end GroundTheory.PAdicHodge.WAPeriodT
