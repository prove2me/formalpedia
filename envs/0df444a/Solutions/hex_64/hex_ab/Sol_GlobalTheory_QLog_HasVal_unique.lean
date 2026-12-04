-- Prove2me | solution 1 for GlobalTheory.QLog.HasVal.unique
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T21:23:09.244157+00:00
-- url     : https://prove2.me/submissions/9e4064dc-3ea8-4a50-9012-7c0dc1416ce0

import Mathlib
import Definitions.hex_fd.hex_45.Def_Development_AbelianVarietyTheory_Definitions_Divisors_GhostFrobenius
import Definitions.hex_a7.hex_46.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FormalCoboundarySmul
import Definitions.hex_ee.hex_c6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EqZeroOfForallPowDvd
import Theorems.hex_3d.hex_36.Thm_GlobalTheory_QLog_IsFrame_eq_zero_of_forall_pow_dvd
import Theorems.hex_1e.hex_8d.Thm_Reformulated_AutPerF_eq_zero_of_forall_pow_dvd


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open MvPowerSeries TensorProduct
open GlobalTheory GlobalTheory.QLog
open GlobalTheory.Katz GlobalTheory.PDivGroup GlobalTheory.Sandwich
variable (p : ℕ) {B O : Type} (Q : Type) [CommRing B] [CommRing Q] [CommRing O] [Algebra B Q]
variable {Q} {σ : Type} {d : ℕ}
variable {p} {θ : B →+* O}
namespace GlobalTheory.QLog
namespace HasVal
theorem _root_.solution [Fintype σ] [DecidableEq σ] (h : IsFrame p Q θ) {z : σ → B}
    {f : MvPowerSeries σ Q} {q q' : Q} (h1 : HasVal p z f q) (h2 : HasVal p z f q') : q = q' := by
  have key : ∀ m : ℕ, ∃ b : B, q - q' = algebraMap B Q (p ^ m * b) := fun m => by
    obtain ⟨N, hN⟩ := h1 m
    obtain ⟨N', hN'⟩ := h2 m
    obtain ⟨b, hb⟩ := hN _ (le_max_left N N')
    obtain ⟨b', hb'⟩ := hN' _ (le_max_right N N')
    exact ⟨b - b', by rw [mul_sub, map_sub, ← hb, ← hb']; ring⟩
  obtain ⟨b, hb⟩ := key 0
  have : (p : B) ^ 0 * b = 0 := h.eq_zero_of_forall_pow_dvd fun m => by
    obtain ⟨c, hc⟩ := key m
    exact ⟨c, h.inj (hb.symm.trans hc)⟩
  rw [this, map_zero, sub_eq_zero] at hb
  exact hb
end HasVal
end GlobalTheory.QLog
