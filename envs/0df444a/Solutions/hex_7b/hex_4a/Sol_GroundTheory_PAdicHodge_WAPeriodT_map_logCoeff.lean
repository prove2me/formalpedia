-- Prove2me | solution 1 for GroundTheory.PAdicHodge.WAPeriodT.map_logCoeff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-19T00:06:26.191126+00:00
-- url     : https://prove2.me/submissions/6c545cec-7743-46eb-9162-7b28a0f1b50d

import Mathlib
import Definitions.hex_23.hex_1e.Def_GroundTheory_PAdicHodge_WAEval
import Definitions.hex_70.hex_37.Def_GroundTheory_PAdicHodge_WACommonKappa
import Definitions.hex_e3.hex_18.Def_GroundTheory_PAdicHodge_BdRTGalois
import Definitions.hex_f6.hex_b9.Def_GroundTheory_PAdicHodge_BCrisPlusInvariants
import Definitions.hex_ac.hex_4f.Def_GroundTheory_PAdicHodge_WAPeriodT
import Theorems.hex_4a.hex_41.Thm_GroundTheory_PAdicHodge_WAPeriodT_natCast_mul_logCoeff
import Theorems.hex_21.hex_46.Thm_GroundTheory_PAdicHodge_PhiModule_UnitOrd_map_one
import Theorems.hex_08.hex_83.Thm_GroundTheory_PAdicHodge_PhiModule_UnitOrd_map_pow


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
theorem _root_.solution (f : 𝔸 →+* 𝔹) {n : ℕ} (hn : n ≠ 0) :
    f (logCoeff p n) = algebraMap ℚ 𝔹 ((-1) ^ (n + 1) / n) := by
  have h := congrArg f (natCast_mul_logCoeff (p := p) hn)
  rw [map_mul, map_natCast, map_pow, map_neg, map_one] at h
  have hn' : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.2 hn
  have hu : IsUnit (n : 𝔹) := by
    have := (isUnit_iff_ne_zero.2 hn').map (algebraMap ℚ 𝔹)
    rwa [map_natCast] at this
  apply hu.mul_left_cancel
  rw [h, ← map_natCast (algebraMap ℚ 𝔹), ← map_mul, mul_div_cancel₀ _ hn', map_pow, map_neg, map_one]
end GroundTheory.PAdicHodge.WAPeriodT
