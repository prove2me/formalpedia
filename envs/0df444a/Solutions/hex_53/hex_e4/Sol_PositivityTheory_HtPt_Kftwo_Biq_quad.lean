-- Prove2me | solution 1 for PositivityTheory.HtPt.Kftwo.Biq.quad
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T23:37:53.825866+00:00
-- url     : https://prove2.me/submissions/f1963482-2680-46cd-8301-9c569b18993e

import Mathlib
import Definitions.hex_26.hex_e0.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_KftwoHostA
import Theorems.hex_7e.hex_1b.Thm_PositivityTheory_HtPt_Kftwo_Biq_int_of_integral
import Theorems.hex_d1.hex_89.Thm_PositivityTheory_HtPt_Kftwo_Biq_of_eq
import Theorems.hex_f5.hex_ab.Thm_PositivityTheory_HtPt_Kftwo_Biq_integral_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField
open PositivityTheory PositivityTheory.HtPt PositivityTheory.HtPt.Kftwo
open PositivityTheory.HtPt.Kftwo.Biq
variable {F : Type} [Field F] [CharZero F] {m : ℕ} (B : Biq F m)
namespace PositivityTheory.HtPt.Kftwo.Biq
theorem _root_.solution {d : ℕ} (hd : d + 1 = 4 * m) (hp : d.Prime) {a b : ℚ} {r s : ℤ} (hr : d * a = r) (hs : d * b = s)
    (h : IsIntegral ℤ ((a : F) + b * B.w)) : (∃ n : ℤ, a = n) ∧ ∃ n : ℤ, b = n := by
  have h' := integral_map B.τ h
  simp only [map_add, map_mul, map_ratCast, B.τw] at h'
  obtain ⟨p, hp'⟩ := int_of_integral (F := F) (q := 2 * a + b) (by
    refine of_eq (h.add h') ?_; push_cast; ring)
  obtain ⟨n, hn⟩ := int_of_integral (F := F) (q := a ^ 2 + a * b + m * b ^ 2) (by
    refine of_eq (h.mul h') ?_; push_cast; linear_combination (b : F) ^ 2 * B.w_sq)
  have hdq : (d : ℚ) + 1 = 4 * m := by exact_mod_cast hd
  have e : s ^ 2 = d * (4 * n - p ^ 2) := by
    have : (s : ℚ) ^ 2 = d * (4 * n - p ^ 2) := by
      rw [← hs, ← hn, ← hp']; linear_combination (d * b ^ 2 : ℚ) * hdq
    exact_mod_cast this
  obtain ⟨t, rfl⟩ : (d : ℤ) ∣ s := (Nat.prime_iff_prime_int.1 hp).dvd_of_dvd_pow ⟨_, e⟩
  have hd0 : (d : ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hb : b = t := by push_cast at hs; exact mul_left_cancel₀ hd0 hs
  refine ⟨⟨2 * m * (p - t) - r, ?_⟩, t, hb⟩
  push_cast
  rw [← hp', ← hr, ← hb]
  linear_combination a * hdq
end PositivityTheory.HtPt.Kftwo.Biq
