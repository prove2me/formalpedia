-- Prove2me | solution 1 for GroundTheory.PAdicHodge.WABridge.gn_of_incl_eq_teich
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T12:10:24.856011+00:00
-- url     : https://prove2.me/submissions/07af90ba-80e4-476e-9c91-6aab4e8e3ed2

import Mathlib
import Definitions.hex_23.hex_1e.Def_GroundTheory_PAdicHodge_WAEval
import Definitions.hex_0b.hex_05.Def_GroundTheory_PAdicHodge_ACrisBdRGalois
import Definitions.hex_46.hex_f8.Def_GroundTheory_PAdicHodge_InstMulSemiringActionGalPlus
import Definitions.hex_09.hex_92.Def_GroundTheory_PAdicHodge_BCrisNewtonApprox
import Definitions.hex_a4.hex_88.Def_GroundTheory_PAdicHodge_WABridgeCris
import Theorems.hex_a4.hex_4c.Thm_GroundTheory_PAdicHodge_TeichLift_zcoeff_teich
import Theorems.hex_a3.hex_bf.Thm_GroundTheory_PAdicHodge_WittTilt_coeffB_toB_algebraMap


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
theorem _root_.solution {x : AInf ℂ_[p] p} {a : Cb p} (h : incl ℂ_[p] p x = (𝓣).teich a)
    {ρ : ℝ} (hρ0 : 0 < ρ) : gn ℂ_[p] p ρ (algebraMap _ 𝔸 x) = ‖a‖ := by
  rw [gn, coeffB_toB_algebraMap, h, TeichLift.zcoeff_teich, TeichLift.gaussNorm_pi_single 0 a hρ0,
    zpow_zero, mul_one]
end GroundTheory.PAdicHodge.WABridge
