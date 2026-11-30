-- Prove2me | solution 1 for PositivityTheory.HtPt.Kftwo.Biq.coords
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T02:28:06.96354+00:00
-- url     : https://prove2.me/submissions/8c83f2e4-09ee-4d49-adcf-a60127141a7f

import Mathlib
import Definitions.hex_26.hex_e0.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_KftwoHostA
import Theorems.hex_d1.hex_89.Thm_PositivityTheory_HtPt_Kftwo_Biq_of_eq
import Theorems.hex_f5.hex_ab.Thm_PositivityTheory_HtPt_Kftwo_Biq_integral_map
import Theorems.hex_5b.hex_3d.Thm_PositivityTheory_HtPt_Kftwo_Biq_integral_int
import Theorems.hex_05.hex_b4.Thm_PositivityTheory_HtPt_Kftwo_Biq_integral_w
import Theorems.hex_a1.hex_d0.Thm_PositivityTheory_HtPt_Kftwo_Biq_integral_i
import Theorems.hex_3c.hex_4b.Thm_PositivityTheory_HtPt_Kftwo_Biq_gauss
import Theorems.hex_53.hex_e4.Thm_PositivityTheory_HtPt_Kftwo_Biq_quad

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
theorem _root_.solution {d : ℕ} (hd : d + 1 = 4 * m) (hp : d.Prime) {x : F} (h : IsIntegral ℤ x) :
    ∃ a b c e : ℤ, x = a + b * B.w + c * B.i + e * (B.w * B.i) := by
  obtain ⟨a, b, c, e, rfl⟩ := B.span x
  have hdF : (d : F) = 4 * m - 1 := by
    have : (d : F) + 1 = 4 * m := by exact_mod_cast hd
    linear_combination this
  have h1 := integral_map B.τ h
  have h2 := integral_map B.σ h
  simp only [map_add, map_mul, map_ratCast, B.τw, B.τi, B.σw, B.σi] at h1 h2
  have hw := B.integral_w
  have hi := B.integral_i
  obtain ⟨⟨b', hb⟩, e', he⟩ := B.gauss (u := d * b) (v := d * e) (by
    refine of_eq ((h1.sub h).mul ((hw.add hw).sub isIntegral_one)) ?_
    push_cast; rw [hdF]; linear_combination (4 * (b + e * B.i) : F) * B.w_sq)
  have hbF : (b' : F) = d * b := by exact_mod_cast congrArg (fun q : ℚ => (q : F)) hb.symm
  have heF : (e' : F) = d * e := by exact_mod_cast congrArg (fun q : ℚ => (q : F)) he.symm
  obtain ⟨⟨a', ha⟩, c', hc⟩ := B.gauss (u := d * a) (v := d * c) (by
    refine of_eq ((((integral_int (d : ℤ)).mul h).sub ((integral_int b').mul hw)).sub
      ((integral_int e').mul (hw.mul hi))) ?_
    push_cast; rw [hbF, heF]; ring)
  have haF : (a' : F) = d * a := by exact_mod_cast congrArg (fun q : ℚ => (q : F)) ha.symm
  have hα : IsIntegral ℤ ((a : F) + b * B.w) := by
    refine of_eq (((integral_int (2 * m : ℤ)).mul (h.add h2)).sub ((integral_int a').add ((integral_int b').mul hw))) ?_
    push_cast; rw [haF, hbF, hdF]; ring
  have hβ : IsIntegral ℤ ((c : F) + e * B.w) := by
    refine of_eq ((hα.sub h).mul hi) ?_
    linear_combination (c + e * B.w : F) * B.i_sq
  obtain ⟨⟨a, rfl⟩, b, rfl⟩ := B.quad hd hp ha hb hα
  obtain ⟨⟨c, rfl⟩, e, rfl⟩ := B.quad hd hp hc he hβ
  exact ⟨a, b, c, e, by simp⟩
end PositivityTheory.HtPt.Kftwo.Biq
