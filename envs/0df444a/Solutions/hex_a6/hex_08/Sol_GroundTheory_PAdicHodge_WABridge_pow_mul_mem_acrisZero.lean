-- Prove2me | solution 1 for GroundTheory.PAdicHodge.WABridge.pow_mul_mem_acrisZero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T22:49:11.135204+00:00
-- url     : https://prove2.me/submissions/ee4d8cd2-fc91-4e19-975d-b0c44d31c814

import Mathlib
import Definitions.hex_90.hex_69.Def_GroundTheory_PAdicHodge_WABridgeApprox
import Definitions.hex_bf.hex_02.Def_GroundTheory_PAdicHodge_WABridge
import Theorems.hex_d6.hex_00.Thm_GroundTheory_PAdicHodge_WABridge_pow_mul_pUnit_neg
import Theorems.hex_0b.hex_3d.Thm_GroundTheory_PAdicHodge_WABridge_exists_eq_zpow_mul_of_gn_le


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
namespace GroundTheory.PAdicHodge.WABridge
theorem _root_.solution {z : 𝔸} {j : ℕ}
    (hz : gn ℂ_[p] p (radA p) z ≤ radA p ^ (-(j : ℤ))) : (p : 𝔸) ^ j * z ∈ ACrisZero ℂ_[p] p := by
  obtain ⟨c, hc, rfl⟩ := exists_eq_zpow_mul_of_gn_le hz
  rw [← mul_assoc, pow_mul_pUnit_neg, one_mul]
  exact hc
end GroundTheory.PAdicHodge.WABridge
