-- Prove2me | solution 1 for Formalism.MainNotions.N.FrobeniusPowerSeries.case2b
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T00:42:22.742634+00:00
-- url     : https://prove2.me/submissions/a8569919-02b5-4109-bc45-a14ccd6fd635

import Mathlib
import Definitions.hex_ef.hex_6b.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_TsumThree
import Definitions.hex_06.hex_8e.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_LogbNn
import Definitions.hex_c2.hex_98.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_DivAddLogbLeEightMulErrorScale
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
noncomputable section
namespace Formalism.MainNotions.N.FrobeniusPowerSeries
private theorem natCast_inv_and_sub_one_inv_bounds_of_eleven_le (l : ℕ) (hl : 11 ≤ l) :
    (l:ℝ) * (l:ℝ)⁻¹ = 1 ∧ ((l:ℝ) - 1) * ((l:ℝ) - 1)⁻¹ = 1 ∧ 0 < (l:ℝ)⁻¹ ∧ 0 < ((l:ℝ) - 1)⁻¹ ∧
      (l:ℝ)⁻¹ ≤ 1 / 11 ∧ ((l:ℝ) - 1)⁻¹ ≤ 1 / 10 ∧ ((l:ℝ) - 1)⁻¹ ≤ 11 / 10 * (l:ℝ)⁻¹ ∧
      ((l:ℝ) - 1)⁻¹ - (l:ℝ)⁻¹ = (l:ℝ)⁻¹ * ((l:ℝ) - 1)⁻¹ := by
  have hL : (11:ℝ) ≤ l := by exact_mod_cast hl
  have h0 : (0:ℝ) < l := by linarith
  have h1 : (0:ℝ) < (l:ℝ) - 1 := by linarith
  have e0 : (l:ℝ) * (l:ℝ)⁻¹ = 1 := mul_inv_cancel₀ h0.ne'
  have e1 : ((l:ℝ) - 1) * ((l:ℝ) - 1)⁻¹ = 1 := mul_inv_cancel₀ h1.ne'
  have p0 : 0 < (l:ℝ)⁻¹ := inv_pos.mpr h0
  have q0 : 0 < ((l:ℝ) - 1)⁻¹ := inv_pos.mpr h1
  have e2 : ((l:ℝ) - 1)⁻¹ - (l:ℝ)⁻¹ = (l:ℝ)⁻¹ * ((l:ℝ) - 1)⁻¹ := by
    linear_combination (-((l:ℝ) - 1)⁻¹) * e0 + (l:ℝ)⁻¹ * e1
  have p11 : (l:ℝ)⁻¹ ≤ 1 / 11 := by
    have := mul_le_mul_of_nonneg_right hL p0.le
    linarith
  have q10 : ((l:ℝ) - 1)⁻¹ ≤ 1 / 10 := by
    have := mul_le_mul_of_nonneg_right (show (10:ℝ) ≤ (l:ℝ) - 1 by linarith) q0.le
    linarith
  have hqp : ((l:ℝ) - 1)⁻¹ ≤ 11 / 10 * (l:ℝ)⁻¹ := by
    have := mul_le_mul_of_nonneg_left q10 p0.le
    linarith
  exact ⟨e0, e1, p0, q0, p11, q10, hqp, e2⟩
private theorem logb_natCast_nonneg_of_one_le_of_eleven_le (l : ℕ) (hl : 11 ≤ l) {x : ℝ} (hx : 1 ≤ x) : 0 ≤ Real.logb l x := by
  have hL : (11:ℝ) ≤ l := by exact_mod_cast hl
  exact Real.logb_nonneg (by linarith) hx
private theorem logb_natCast_le_logb_of_le_of_eleven_le (l : ℕ) (hl : 11 ≤ l) {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) :
    Real.logb l x ≤ Real.logb l y := by
  have hL : (11:ℝ) ≤ l := by exact_mod_cast hl
  exact Real.logb_le_logb_of_le (by linarith) hx hxy
private theorem real_bounds_logb_and_nonneg_inv_mul_of_eleven_le (l : ℕ) (hl : 11 ≤ l) (b wm S η : ℕ) (hb : 1 ≤ b) :
    Sg l (b + η + S) wm S η = ((b + η + S : ℕ) : ℝ) * ((l:ℝ)⁻¹) ^ 2 + (wm:ℝ) * (l:ℝ)⁻¹ +
      (S:ℝ) * (l:ℝ)⁻¹ + (η:ℝ) * (l:ℝ)⁻¹ + Real.logb l (2 * ((b + η + S : ℕ) : ℝ)) + 1 ∧
    0 ≤ ((b + η + S : ℕ) : ℝ) * ((l:ℝ)⁻¹) ^ 2 ∧ 0 ≤ (wm:ℝ) * (l:ℝ)⁻¹ ∧ 0 ≤ (S:ℝ) * (l:ℝ)⁻¹ ∧
    0 ≤ (η:ℝ) * (l:ℝ)⁻¹ ∧ 0 ≤ Real.logb l (2 * ((b + η + S : ℕ) : ℝ)) ∧
    ((b + η + S : ℕ) : ℝ) = (b:ℝ) + η + S := by
  have hHc : ((b + η + S : ℕ) : ℝ) = (b:ℝ) + η + S := by push_cast; ring
  have hb1 : (1:ℝ) ≤ b := by exact_mod_cast hb
  have hη0 : (0:ℝ) ≤ η := by positivity
  have hS0 : (0:ℝ) ≤ S := by positivity
  refine ⟨?_, by positivity, by positivity, by positivity, by positivity,
    logb_natCast_nonneg_of_one_le_of_eleven_le l hl (by rw [hHc]; linarith), hHc⟩
  unfold Sg
  ring
end Formalism.MainNotions.N.FrobeniusPowerSeries
end
end

set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.FrobeniusPowerSeries
namespace Formalism.MainNotions.N.FrobeniusPowerSeries
theorem _root_.solution (l : ℕ) (hl : 11 ≤ l) (b wm w S η b₀ : ℕ) (hb : 1 ≤ b) (hη : 20 * η ≤ b) (hS : 20 * S ≤ b)
    (hwm : 20 * wm ≤ b) (hw : w ≤ wm) (hw1 : 1 ≤ w) (hb₀ : b ≤ b₀) (hb₀' : b₀ ≤ b + η) (A : ℝ)
    (hA : A ≤ ((b₀ : ℝ) + S + η) / l + 2 * Sg l (b + η + S) wm S η) (hwA : (w : ℝ) ≤ A + η) :
    (w : ℝ) - ((b₀ : ℝ) + S) / l + 2 + Real.logb l w ≤ η + 5 * Sg l (b + η + S) wm S η - 1 ∧
    ∀ Cb : ℝ, 2 ≤ Cb → b₀ + S ≤ l * w →
      ¬ |(l : ℝ) * w - b| ≤
        Cb * ((l : ℝ) * η + (l : ℝ) * S + (b : ℝ) / l + w + (l : ℝ) * Real.logb l (2 * ((b + η + S : ℕ) : ℝ))) →
      (η : ℝ) < 4 * Sg l (b + η + S) wm S η := by
  obtain ⟨e0, e1, p0, q0, p11, q10, hqp, e2⟩ := natCast_inv_and_sub_one_inv_bounds_of_eleven_le l hl
  obtain ⟨hES, n1, n2, n3, n4, hlg, hHc⟩ := real_bounds_logb_and_nonneg_inv_mul_of_eleven_le l hl b wm S η hb
  have hL : (11:ℝ) ≤ l := by exact_mod_cast hl
  have hl0 : (0:ℝ) < l := by linarith
  have hb1 : (1:ℝ) ≤ b := by exact_mod_cast hb
  have hη0 : (0:ℝ) ≤ η := by positivity
  have hS0 : (0:ℝ) ≤ S := by positivity
  have hw1r : (1:ℝ) ≤ w := by exact_mod_cast hw1
  have hwwm : (w:ℝ) ≤ wm := by exact_mod_cast hw
  have hwmb : 20 * (wm:ℝ) ≤ b := by exact_mod_cast hwm
  have hbb0 : (b:ℝ) ≤ b₀ := by exact_mod_cast hb₀
  have hb0b : (b₀:ℝ) ≤ b + η := by exact_mod_cast hb₀'
  have hE1 : 1 ≤ Sg l (b + η + S) wm S η := by linarith
  simp only [div_eq_mul_inv] at hA ⊢
  constructor
  · have hlogw : Real.logb l (w:ℝ) ≤ Real.logb l (2 * ((b + η + S : ℕ) : ℝ)) :=
      logb_natCast_le_logb_of_le_of_eleven_le l hl (by linarith) (by rw [hHc]; linarith)
    linarith
  · intro Cb hCb hle hnot
    have hler : (b₀:ℝ) + S ≤ l * w := by exact_mod_cast hle
    rw [not_le, abs_of_nonneg (by linarith : (0:ℝ) ≤ (l:ℝ) * w - b)] at hnot
    have a1 : 0 ≤ (l:ℝ) * η := by positivity
    have a2 : 0 ≤ (l:ℝ) * S := by positivity
    have a3 : 0 ≤ (b:ℝ) * (l:ℝ)⁻¹ := by positivity
    have a4 : 0 ≤ (l:ℝ) * Real.logb l (2 * ((b + η + S : ℕ) : ℝ)) := mul_nonneg hl0.le hlg
    have hX0 : 0 ≤ (l:ℝ) * η + l * S + b * (l:ℝ)⁻¹ + w +
        l * Real.logb l (2 * ((b + η + S : ℕ) : ℝ)) := by linarith
    have hCX := mul_le_mul_of_nonneg_right hCb hX0
    have hlA := mul_le_mul_of_nonneg_left hwA hl0.le
    have hA' := mul_le_mul_of_nonneg_left hA hl0.le
    have iA : (l:ℝ) * (((b₀:ℝ) + S + η) * (l:ℝ)⁻¹) = b₀ + S + η := by
      linear_combination ((b₀:ℝ) + S + η) * e0
    have hSl : (S:ℝ) ≤ l * S := by nlinarith
    have key : (l:ℝ) * η - 2 * η < 2 * ((l:ℝ) * Sg l (b + η + S) wm S η) := by linarith
    by_contra hc
    push_neg at hc
    linarith [mul_le_mul_of_nonneg_left hc (show (0:ℝ) ≤ (l:ℝ) - 2 by linarith),
      mul_nonneg (show (0:ℝ) ≤ (l:ℝ) - 4 by linarith)
        (show (0:ℝ) ≤ Sg l (b + η + S) wm S η by linarith)]
end Formalism.MainNotions.N.FrobeniusPowerSeries
