-- Prove2me | solution 1 for GroundTheory.PAdicHodge.ACris.rpow_sig
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T14:50:32.576873+00:00
-- url     : https://prove2.me/submissions/77626f37-f624-4146-a54b-2b80e9c38038

import Mathlib
import Definitions.hex_d0.hex_e1.Def_GroundTheory_PAdicHodge_BCrisNewtonSlope
import Definitions.hex_62.hex_0f.Def_GroundTheory_PAdicHodge_BCrisNewtonDom
import Definitions.hex_f6.hex_b9.Def_GroundTheory_PAdicHodge_BCrisPlusInvariants
import Definitions.hex_68.hex_d7.Def_GroundTheory_PAdicHodge_BCrisNewtonValue
import Theorems.hex_b6.hex_9a.Thm_GroundTheory_PAdicHodge_ACris_inv_p_pos
import Theorems.hex_58.hex_91.Thm_GroundTheory_PAdicHodge_ACris_log_inv_p_neg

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
open GroundTheory.PAdicHodge.ACris
open _root_.WittVector Laurent Polynomial WittTilt
variable {p : ℕ} [hp : Fact p.Prime]
local notation "𝔸" => Localization.Away (p : AInf ℂ_[p] p)
local notation "𝔹" => BDeRhamPlus (normInteger ℂ_[p]) p
namespace GroundTheory.PAdicHodge.ACris
theorem _root_.solution {ρ : ℝ} (hρ : 0 < ρ) : ((p : ℝ)⁻¹) ^ sig p ρ = ρ := by
  rw [Real.rpow_def_of_pos inv_p_pos]
  have : Real.log (p : ℝ)⁻¹ * sig p ρ = Real.log ρ := by
    unfold sig
    rw [← mul_div_assoc]
    exact mul_div_cancel_left₀ _ log_inv_p_neg.ne
  rw [this, Real.exp_log hρ]
end GroundTheory.PAdicHodge.ACris
