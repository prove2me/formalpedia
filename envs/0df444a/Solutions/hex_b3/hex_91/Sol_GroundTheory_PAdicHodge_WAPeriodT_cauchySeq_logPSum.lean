-- Prove2me | solution 1 for GroundTheory.PAdicHodge.WAPeriodT.cauchySeq_logPSum
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-19T00:13:26.23663+00:00
-- url     : https://prove2.me/submissions/178f4f1b-8540-4c13-93cd-e20a44a34063

import Mathlib
import Definitions.hex_23.hex_1e.Def_GroundTheory_PAdicHodge_WAEval
import Definitions.hex_70.hex_37.Def_GroundTheory_PAdicHodge_WACommonKappa
import Definitions.hex_e3.hex_18.Def_GroundTheory_PAdicHodge_BdRTGalois
import Definitions.hex_f6.hex_b9.Def_GroundTheory_PAdicHodge_BCrisPlusInvariants
import Definitions.hex_ac.hex_4f.Def_GroundTheory_PAdicHodge_WAPeriodT
import Theorems.hex_68.hex_42.Thm_P2M_GroundTheory_PAdicHodge_WAPeriodT_extNorm_pow__d2bd0b7ae95e
import Theorems.hex_45.hex_8d.Thm_GroundTheory_PAdicHodge_WAPeriodT_extNorm_awayToExt_logCoeff_le
import Theorems.hex_f6.hex_84.Thm_GroundTheory_PAdicHodge_WAPeriodT_tendsto_inv_pow_factorization_mul_pow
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
theorem _root_.solution {ρ : Set.Ioo (0 : ℝ) 1} {z : 𝔸} {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    (hz : ∀ σ : Set.Ioc (0 : ℝ) ρ, (𝓣).extNorm ρ σ (awayToExt p ρ z) ≤ a) (k : ℕ) :
    CauchySeq fun N => awayToExt p ρ (logPSum p z k N) := by
  refine (𝓣).cauchySeq_of_increments fun σ => ?_
  have hbd : ∀ N, (𝓣).extNorm ρ σ (awayToExt p ρ (logPSum p z k (N + 1)) -
      awayToExt p ρ (logPSum p z k N)) ≤ (σ : ℝ)⁻¹ ^ (N + k).factorization p * a ^ N := by
    intro N
    rw [← map_sub, logPSum, logPSum, Finset.sum_range_succ, add_sub_cancel_left, map_mul,
      (𝓣).extNorm_mul, map_pow, extNorm_pow']
    exact mul_le_mul (extNorm_awayToExt_logCoeff_le ρ σ (N + k))
      (pow_le_pow_left₀ ((𝓣).extNorm_nonneg σ _) (hz σ) N) (pow_nonneg ((𝓣).extNorm_nonneg σ _) N)
      (by have := rad_pos ρ σ; positivity)
  exact squeeze_zero (fun N => (𝓣).extNorm_nonneg σ _) hbd
    (tendsto_inv_pow_factorization_mul_pow (rad_pos ρ σ) ha0 ha1 k)
end GroundTheory.PAdicHodge.WAPeriodT
