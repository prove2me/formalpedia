-- Prove2me | solution 1 for GroundTheory.PAdicHodge.WABridge.mem_acrisZero_of_gn_le_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T13:17:23.747405+00:00
-- url     : https://prove2.me/submissions/be5e1b2e-6c8f-4b63-b542-09f2da10960b

import Mathlib
import Definitions.hex_23.hex_1e.Def_GroundTheory_PAdicHodge_WAEval
import Definitions.hex_0b.hex_05.Def_GroundTheory_PAdicHodge_ACrisBdRGalois
import Definitions.hex_46.hex_f8.Def_GroundTheory_PAdicHodge_InstMulSemiringActionGalPlus
import Definitions.hex_09.hex_92.Def_GroundTheory_PAdicHodge_BCrisNewtonApprox
import Definitions.hex_a4.hex_88.Def_GroundTheory_PAdicHodge_WABridgeCris
import Theorems.hex_52.hex_0a.Thm_GroundTheory_PAdicHodge_WABridge_radA_pos
import Theorems.hex_84.hex_07.Thm_GroundTheory_PAdicHodge_WABridge_radA_lt_one
import Theorems.hex_5c.hex_ac.Thm_GroundTheory_PAdicHodge_WABridge_gn_radA_natCast_p
import Theorems.hex_56.hex_ee.Thm_GroundTheory_PAdicHodge_WABridge_exists_eq_pow_mul_of_gn_le
import Theorems.hex_b9.hex_c0.Thm_GroundTheory_PAdicHodge_WABridge_isUnit_p_away
import Theorems.hex_d3.hex_89.Thm_GroundTheory_PAdicHodge_Robba_IsGaussScaling_pow
import Theorems.hex_a8.hex_75.Thm_GroundTheory_PAdicHodge_WittTilt_gn_mul
import Theorems.hex_f6.hex_85.Thm_GroundTheory_PAdicHodge_WittTilt_gn_pow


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
open GroundTheory.PAdicHodge.WABridge
open _root_.WittVector WittTilt WAEval TeichLift ACris PhiGamma IsPerfectoidField
variable {p : ℕ} [hp : Fact p.Prime]
local notation "𝓣" => teichLift ℂ_[p] p
local notation "𝔸" => Localization.Away (p : AInf ℂ_[p] p)
local notation "𝔹" => BDeRhamPlus (normInteger ℂ_[p]) p
local notation "θ" => fontaineTheta (normInteger ℂ_[p]) p
namespace GroundTheory.PAdicHodge.WABridge
theorem _root_.solution {z : 𝔸} (hz : gn ℂ_[p] p (radA p) z ≤ 1) :
    z ∈ ACrisZero ℂ_[p] p := by
  obtain ⟨k, x, hx⟩ := IsLocalization.Away.surj (p : AInf ℂ_[p] p) z
  have hgx : gn ℂ_[p] p (radA p) (algebraMap _ 𝔸 x) ≤ radA p ^ k := by
    rw [← hx, map_natCast, gn_mul (K := ℂ_[p]) (p := p) (radA_pos (p := p)) (radA_lt_one (p := p)),
      gn_pow (K := ℂ_[p]) (p := p) (radA_pos (p := p)) (radA_lt_one (p := p)), gn_radA_natCast_p]
    exact mul_le_of_le_one_left (pow_nonneg (radA_pos (p := p)).le k) hz
  obtain ⟨c, hc, hcx⟩ := exists_eq_pow_mul_of_gn_le k x hgx
  have e : z = c := by
    have h1 : z * (p : 𝔸) ^ k = c * (p : 𝔸) ^ k := by
      rw [mul_comm c, ← hcx, ← hx, map_natCast]
    exact (isUnit_p_away.pow k).mul_right_cancel h1
  rw [e]; exact hc
end GroundTheory.PAdicHodge.WABridge
