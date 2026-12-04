-- Prove2me | solution 1 for GroundTheory.PAdicHodge.WABridge.gn_pUnit_zpow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T13:10:51.047632+00:00
-- url     : https://prove2.me/submissions/d458198c-0022-42f8-b1a7-17d86fde4287

import Mathlib
import Definitions.hex_23.hex_1e.Def_GroundTheory_PAdicHodge_WAEval
import Definitions.hex_0b.hex_05.Def_GroundTheory_PAdicHodge_ACrisBdRGalois
import Definitions.hex_46.hex_f8.Def_GroundTheory_PAdicHodge_InstMulSemiringActionGalPlus
import Definitions.hex_09.hex_92.Def_GroundTheory_PAdicHodge_BCrisNewtonApprox
import Definitions.hex_a4.hex_88.Def_GroundTheory_PAdicHodge_WABridgeCris
import Theorems.hex_52.hex_0a.Thm_GroundTheory_PAdicHodge_WABridge_radA_pos
import Theorems.hex_84.hex_07.Thm_GroundTheory_PAdicHodge_WABridge_radA_lt_one
import Theorems.hex_5c.hex_ac.Thm_GroundTheory_PAdicHodge_WABridge_gn_radA_natCast_p
import Theorems.hex_e6.hex_6f.Thm_GroundTheory_PAdicHodge_WAEval_coe_pUnit
import Theorems.hex_a8.hex_75.Thm_GroundTheory_PAdicHodge_WittTilt_gn_mul
import Theorems.hex_11.hex_f1.Thm_GroundTheory_PAdicHodge_WittTilt_gn_one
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
theorem _root_.solution (k : ℤ) : gn ℂ_[p] p (radA p) ((pUnit p ^ k : 𝔸ˣ) : 𝔸) = radA p ^ k := by
  have hnat : ∀ n : ℕ, gn ℂ_[p] p (radA p) ((pUnit p ^ n : 𝔸ˣ) : 𝔸) = radA p ^ n := by
    intro n
    rw [Units.val_pow_eq_pow_val, coe_pUnit, map_natCast, gn_pow (K := ℂ_[p]) (p := p) (radA_pos (p := p)) (radA_lt_one (p := p)),
      gn_radA_natCast_p]
  have hinv : ∀ u : 𝔸ˣ, gn ℂ_[p] p (radA p) ((u⁻¹ : 𝔸ˣ) : 𝔸) *
      gn ℂ_[p] p (radA p) (u : 𝔸) = 1 := by
    intro u
    rw [← gn_mul (K := ℂ_[p]) (p := p) (radA_pos (p := p)) (radA_lt_one (p := p)), ← Units.val_mul, inv_mul_cancel, Units.val_one,
      gn_one (K := ℂ_[p]) (p := p) (radA_pos (p := p)) (radA_lt_one (p := p))]
  rcases k with n | n
  · rw [Int.ofNat_eq_natCast, zpow_natCast, hnat, zpow_natCast]
  · rw [zpow_negSucc, zpow_negSucc]
    have h := hinv (pUnit p ^ (n + 1))
    rw [← hnat]
    exact eq_inv_of_mul_eq_one_left h
end GroundTheory.PAdicHodge.WABridge
