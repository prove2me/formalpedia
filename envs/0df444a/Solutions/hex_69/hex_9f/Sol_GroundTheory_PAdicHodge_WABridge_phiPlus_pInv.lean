-- Prove2me | solution 1 for GroundTheory.PAdicHodge.WABridge.phiPlus_pInv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T20:20:24.933101+00:00
-- url     : https://prove2.me/submissions/bba13c1a-70bb-4c8a-819d-229a0e63d391

import Mathlib
import Definitions.hex_90.hex_69.Def_GroundTheory_PAdicHodge_WABridgeApprox
import Definitions.hex_bf.hex_02.Def_GroundTheory_PAdicHodge_WABridge
import Theorems.hex_21.hex_46.Thm_GroundTheory_PAdicHodge_PhiModule_UnitOrd_map_one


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
open _root_.WittVector WittTilt WAEval TeichLift PhiGamma Laurent ACris
variable {p : ℕ} [hp : Fact p.Prime]
local notation "𝓣" => teichLift ℂ_[p] p
local notation "𝔸" => Localization.Away (p : AInf ℂ_[p] p)
local notation "𝔹" => BDeRhamPlus (normInteger ℂ_[p]) p
set_option maxHeartbeats 1000000
namespace GroundTheory.PAdicHodge.WABridge
theorem _root_.solution : phiPlus ℂ_[p] p (pInv p) = pInv p := by
  have h0 : algebraMap (ACris ℂ_[p] p) (BCrisPlus ℂ_[p] p) (p : ACris ℂ_[p] p) * pInv p = 1 :=
    IsLocalization.Away.mul_invSelf (p : ACris ℂ_[p] p)
  have hφP : phiPlus ℂ_[p] p (algebraMap (ACris ℂ_[p] p) (BCrisPlus ℂ_[p] p) (p : ACris ℂ_[p] p)) =
      algebraMap (ACris ℂ_[p] p) (BCrisPlus ℂ_[p] p) (p : ACris ℂ_[p] p) := by
    rw [phiPlus_algebraMap, phi_natCast_p]
  have h1 : phiPlus ℂ_[p] p (pInv p) *
      algebraMap (ACris ℂ_[p] p) (BCrisPlus ℂ_[p] p) (p : ACris ℂ_[p] p) = 1 := by
    conv_lhs => rw [← hφP]
    rw [← map_mul, mul_comm, h0, map_one]
  calc phiPlus ℂ_[p] p (pInv p) = phiPlus ℂ_[p] p (pInv p) *
        (algebraMap (ACris ℂ_[p] p) (BCrisPlus ℂ_[p] p) (p : ACris ℂ_[p] p) * pInv p) := by
        rw [h0, mul_one]
    _ = pInv p := by rw [← mul_assoc, h1, one_mul]
end GroundTheory.PAdicHodge.WABridge
