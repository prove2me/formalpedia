-- Prove2me | solution 1 for GroundTheory.PAdicHodge.WAPeriodT.extNorm_muA_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-19T00:03:36.082792+00:00
-- url     : https://prove2.me/submissions/2ce34259-d86d-4ec0-b5e6-73f55e660c7a

import Mathlib
import Definitions.hex_23.hex_1e.Def_GroundTheory_PAdicHodge_WAEval
import Definitions.hex_70.hex_37.Def_GroundTheory_PAdicHodge_WACommonKappa
import Definitions.hex_e3.hex_18.Def_GroundTheory_PAdicHodge_BdRTGalois
import Definitions.hex_f6.hex_b9.Def_GroundTheory_PAdicHodge_BCrisPlusInvariants
import Definitions.hex_ac.hex_4f.Def_GroundTheory_PAdicHodge_WAPeriodT
import Theorems.hex_7a.hex_3c.Thm_GroundTheory_PAdicHodge_Laurent_gaussNorm_le
import Theorems.hex_21.hex_46.Thm_GroundTheory_PAdicHodge_PhiModule_UnitOrd_map_one
import Theorems.hex_da.hex_b9.Thm_GroundTheory_PAdicHodge_TeichLift_DigLe_gaussNorm_le
import Theorems.hex_32.hex_08.Thm_GroundTheory_PAdicHodge_TeichLift_TeichFrob_pow_zero
import Theorems.hex_40.hex_04.Thm_GroundTheory_PAdicHodge_TeichLift_mem_int_iff
import Theorems.hex_08.hex_a2.Thm_GroundTheory_PAdicHodge_WittTilt_incl_mem_int
import Theorems.hex_e0.hex_89.Thm_GroundTheory_PAdicHodge_WittTilt_teichLift_red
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
theorem _root_.solution (ε : 𝒪♭) (ρ : Set.Ioo (0 : ℝ) 1) (σ : Set.Ioc (0 : ℝ) ρ) :
    (𝓣).extNorm ρ σ (awayToExt p ρ (muA p ε)) ≤ max ‖ε - 1‖ σ := by
  rw [muA, awayToExt_apply, extNorm_coe]
  show gaussNorm ((𝓣).coeffB (toB ℂ_[p] p (algebraMap _ 𝔸 (AInf.mu ε)))) σ ≤ _
  rw [toB_algebraMap, coeffB_algebraMap]
  have hσ0 := rad_pos ρ σ
  have hσ1 := rad_lt_one ρ σ
  refine gaussNorm_le fun n => ?_
  rcases lt_or_ge n 0 with hn | hn
  · rw [(𝓣).zcoeff_of_neg _ hn, norm_zero, zero_mul]; positivity
  · lift n to ℕ using hn
    rw [zcoeff_natCast, zpow_natCast]
    rcases n with _ | n
    · have h0 : (AInf.mu ε).coeff 0 = ε - 1 := by
        rw [AInf.mu, ← WittVector.constantCoeff_apply, map_sub, map_one, WittVector.constantCoeff_apply,
          WittVector.teichmuller_coeff_zero]
      rw [pow_zero, mul_one, coeff_zero, teichLift_red, incl_coeff, h0, norm_algebraMap_preTilt]
      exact le_max_left _ _
    · refine le_trans ?_ (le_max_right _ _)
      calc ‖(𝓣).coeff (incl ℂ_[p] p (AInf.mu ε)) (n + 1)‖ * (σ : ℝ) ^ (n + 1) ≤ 1 * (σ : ℝ) ^ 1 :=
            mul_le_mul ((𝓣).mem_int_iff.1 (incl_mem_int _) _)
              (pow_le_pow_of_le_one hσ0.le hσ1.le (by omega)) (by positivity) zero_le_one
        _ = σ := by rw [one_mul, pow_one]
end GroundTheory.PAdicHodge.WAPeriodT
