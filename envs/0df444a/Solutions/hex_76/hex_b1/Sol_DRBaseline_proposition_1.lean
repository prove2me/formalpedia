-- Prove2me | solution 1 for DRBaseline.proposition_1
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-07T14:02:04.090603+00:00
-- url     : https://prove2.me/submissions/668bef25-3caf-4061-bb9a-92e30fa47730

import Mathlib
import Definitions.hex_62.hex_4c.Def_DRBaseline_IsCustomerOptimal
import Definitions.hex_31.hex_fa.Def_DRBaseline_omega1
import Definitions.hex_a3.hex_62.Def_DRBaseline_omega2

namespace DRBaselineP1

open DRBaseline

/-- A strict maximizer over `s ≤ ω` is the unique solution. -/
lemma iff_of_strict {cs b r ω y : ℝ} (hy : y ≤ ω)
    (h : ∀ s', s' ≤ ω → s' ≠ y → customerObj cs b r ω s' < customerObj cs b r ω y) :
    ∀ x, IsCustomerOptimal cs b r ω x ↔ x = y := by
  intro x
  constructor
  · intro hx
    by_contra hne
    have h1 := h x hx.1 hne
    have h2 := hx.2 y hy
    linarith
  · rintro rfl
    refine ⟨hy, fun s' hs' => ?_⟩
    by_cases hs : s' = x
    · rw [hs]
    · exact (h s' hs' hs).le

lemma strict_omega {cs b r ω : ℝ} (hcs : 0 < cs) (hb : 0 ≤ b)
    (h1 : cs * ω < r) (h2 : cs * ω ^ 2 < 2 * b * r) :
    ∀ s', s' ≤ ω → s' ≠ ω → customerObj cs b r ω s' < customerObj cs b r ω ω := by
  intro s' hs' hne
  have hlt : s' < ω := lt_of_le_of_ne hs' hne
  unfold customerObj estReduction
  rw [show b - (ω - ω) = b by ring, max_eq_left hb]
  rcases le_total (b - (ω - s')) 0 with h | h
  · rw [max_eq_right h]; nlinarith [sq_nonneg s']
  · rw [max_eq_left h]
    have : 0 < (ω - s') * (r - cs / 2 * (ω + s')) :=
      mul_pos (by linarith) (by nlinarith)
    nlinarith

lemma weak_omega {cs b r ω : ℝ} (hcs : 0 < cs) (hb : 0 ≤ b)
    (h1 : cs * ω ≤ r) (h2 : cs * ω ^ 2 ≤ 2 * b * r) :
    IsCustomerOptimal cs b r ω ω := by
  refine ⟨le_rfl, fun s' hs' => ?_⟩
  unfold customerObj estReduction
  rw [show b - (ω - ω) = b by ring, max_eq_left hb]
  rcases le_total (b - (ω - s')) 0 with h | h
  · rw [max_eq_right h]; nlinarith [sq_nonneg s']
  · rw [max_eq_left h]
    have : 0 ≤ (ω - s') * (r - cs / 2 * (ω + s')) :=
      mul_nonneg (by linarith) (by nlinarith)
    nlinarith

lemma strict_a {cs b r ω a : ℝ} (hcs : 0 < cs) (ha : r = cs * a) (hr : 0 < r)
    (h1 : a < ω) (h2 : 2 * ω < 2 * b + a) :
    ∀ s', s' ≤ ω → s' ≠ a → customerObj cs b r ω s' < customerObj cs b r ω a := by
  have ha0 : 0 < a := by
    by_contra h; have h := not_lt.1 h; nlinarith
  intro s' hs' hne
  unfold customerObj estReduction
  rw [max_eq_left (show (0 : ℝ) ≤ b - (ω - a) by linarith)]
  rcases le_total (b - (ω - s')) 0 with h | h
  · rw [max_eq_right h]
    have : 0 < cs * a * (2 * b - 2 * ω + a) := mul_pos (mul_pos hcs ha0) (by linarith)
    subst ha; nlinarith [sq_nonneg s', mul_pos hcs hcs]
  · rw [max_eq_left h]
    have : 0 < cs * (a - s') ^ 2 := mul_pos hcs (by
      have : a - s' ≠ 0 := sub_ne_zero.mpr (Ne.symm hne)
      positivity)
    subst ha; nlinarith

lemma strict_zero_B {cs b r ω a : ℝ} (hcs : 0 < cs) (ha : r = cs * a) (hr : 0 < r)
    (h : 2 * b + a < 2 * ω) :
    ∀ s', s' ≤ ω → s' ≠ 0 → customerObj cs b r ω s' < customerObj cs b r ω 0 := by
  have ha0 : 0 < a := by
    by_contra h; have h := not_lt.1 h; nlinarith
  intro s' hs' hne
  unfold customerObj estReduction
  have h0 : 0 ≤ r * max (b - (ω - 0)) 0 - cs / 2 * 0 ^ 2 := by
    have := le_max_right (b - (ω - 0)) 0; nlinarith
  rcases le_total (b - (ω - s')) 0 with hh | hh
  · rw [max_eq_right hh]
    have : 0 < s' ^ 2 := by positivity
    nlinarith
  · rw [max_eq_left hh]
    have : 0 < cs * a * (2 * ω - 2 * b - a) := mul_pos (mul_pos hcs ha0) (by linarith)
    subst ha; nlinarith [mul_nonneg hcs.le (sq_nonneg (a - s'))]

lemma weak_zero_B {cs b r ω a : ℝ} (hcs : 0 < cs) (ha : r = cs * a) (ha0 : 0 ≤ a)
    (hω : 0 ≤ ω) (h : 2 * b + a ≤ 2 * ω) : IsCustomerOptimal cs b r ω 0 := by
  refine ⟨hω, fun s' hs' => ?_⟩
  unfold customerObj estReduction
  have h0 : 0 ≤ r * max (b - (ω - 0)) 0 - cs / 2 * 0 ^ 2 := by
    have := le_max_right (b - (ω - 0)) 0
    have : 0 ≤ r := by rw [ha]; positivity
    nlinarith
  rcases le_total (b - (ω - s')) 0 with hh | hh
  · rw [max_eq_right hh]
    nlinarith [sq_nonneg s']
  · rw [max_eq_left hh]
    have : 0 ≤ cs * a * (2 * ω - 2 * b - a) :=
      mul_nonneg (mul_nonneg hcs.le ha0) (by linarith)
    subst ha; nlinarith [mul_nonneg hcs.le (sq_nonneg (a - s'))]

lemma strict_zero_A {cs b r ω a : ℝ} (hcs : 0 < cs) (ha : r = cs * a)
    (hω : 0 ≤ ω) (hωa : ω ≤ a) (h : 2 * b * r < cs * ω ^ 2) :
    ∀ s', s' ≤ ω → s' ≠ 0 → customerObj cs b r ω s' < customerObj cs b r ω 0 := by
  intro s' hs' hne
  unfold customerObj estReduction
  have h0 : 0 ≤ r * max (b - (ω - 0)) 0 - cs / 2 * 0 ^ 2 := by
    have := le_max_right (b - (ω - 0)) 0
    have : 0 ≤ r := by rw [ha]; nlinarith
    nlinarith
  rcases le_total (b - (ω - s')) 0 with hh | hh
  · rw [max_eq_right hh]
    have : 0 < s' ^ 2 := by positivity
    nlinarith
  · rw [max_eq_left hh]
    have : 0 ≤ (ω - s') * (cs * (2 * a - ω - s')) :=
      mul_nonneg (by linarith) (mul_nonneg hcs.le (by linarith))
    subst ha; nlinarith

lemma weak_zero_A {cs b r ω a : ℝ} (hcs : 0 < cs) (ha : r = cs * a)
    (hω : 0 ≤ ω) (hωa : ω ≤ a) (h : 2 * b * r ≤ cs * ω ^ 2) :
    IsCustomerOptimal cs b r ω 0 := by
  refine ⟨hω, fun s' hs' => ?_⟩
  unfold customerObj estReduction
  have h0 : 0 ≤ r * max (b - (ω - 0)) 0 - cs / 2 * 0 ^ 2 := by
    have := le_max_right (b - (ω - 0)) 0
    have : 0 ≤ r := by rw [ha]; nlinarith
    nlinarith
  rcases le_total (b - (ω - s')) 0 with hh | hh
  · rw [max_eq_right hh]
    nlinarith [sq_nonneg s']
  · rw [max_eq_left hh]
    have : 0 ≤ (ω - s') * (cs * (2 * a - ω - s')) :=
      mul_nonneg (by linarith) (mul_nonneg hcs.le (by linarith))
    subst ha; nlinarith

lemma strict_zero_r {cs b ω : ℝ} (hcs : 0 < cs) :
    ∀ s', s' ≤ ω → s' ≠ 0 → customerObj cs b 0 ω s' < customerObj cs b 0 ω 0 := by
  intro s' _ hne
  unfold customerObj estReduction
  have : 0 < s' ^ 2 := by positivity
  nlinarith

/-- Every solution has `S(x) > 0 ↔ x > 0` when `r > 0`, `ω > 0`. -/
lemma est_pos {cs b r ω x : ℝ} (hcs : 0 < cs) (hr : 0 < r) (hω : 0 < ω)
    (hx : IsCustomerOptimal cs b r ω x) : 0 < estReduction b ω x ↔ 0 < x := by
  have h0 := hx.2 0 hω.le
  unfold customerObj estReduction at h0
  unfold estReduction
  have hm0 := le_max_right (b - (ω - 0)) 0
  have hm1 := le_max_left (b - (ω - 0)) 0
  constructor
  · intro hS
    rw [lt_max_iff] at hS
    rcases hS with hS | hS
    · rw [max_eq_left hS.le] at h0
      by_contra hx0
      have hx0 := not_lt.1 hx0
      rcases hx0.lt_or_eq with hneg | rfl
      · nlinarith [sq_nonneg x]
      · -- shift `t = min(ω, r/c_s) > 0` instead of `0`
        set t := min ω (r / cs) with ht
        have ht0 : 0 < t := lt_min hω (div_pos hr hcs)
        have hta : cs * t ≤ r := by
          have := min_le_right ω (r / cs)
          rw [le_div_iff₀ hcs] at this; linarith
        have h1 := hx.2 t (min_le_left _ _)
        unfold customerObj estReduction at h1
        rw [max_eq_left (by linarith : (0:ℝ) ≤ b - (ω - t))] at h1
        rw [max_eq_left hS.le] at h1
        nlinarith
    · exact absurd hS (lt_irrefl _)
  · intro hxp
    by_contra hS
    have hS := not_lt.1 hS
    rw [max_le_iff] at hS
    rw [max_eq_right hS.1] at h0
    nlinarith [sq_pos_of_pos hxp]

end DRBaselineP1

open DRBaseline DRBaselineP1 in
theorem solution (Ω cs b r ω : ℝ) (hΩ : 0 < Ω) (hcs : 0 < cs) (hb : 0 ≤ b) (hr : 0 ≤ r)
    (hω0 : 0 ≤ ω) (hω2 : ω ≤ 2 * Ω) :
    (omega2 Ω cs b r ≤ omega1 Ω cs b r ∧ min b (2 * Ω) ≤ omega1 Ω cs b r) ∧
    (omega1 Ω cs b r < ω → ∀ x : ℝ, IsCustomerOptimal cs b r ω x ↔ x = 0) ∧
    (ω = omega1 Ω cs b r → omega1 Ω cs b r < 2 * Ω → IsCustomerOptimal cs b r ω 0) ∧
    (omega2 Ω cs b r < ω → ω < omega1 Ω cs b r →
      r / cs ≤ ω ∧ ∀ x : ℝ, IsCustomerOptimal cs b r ω x ↔ x = r / cs) ∧
    (ω ≤ omega2 Ω cs b r → IsCustomerOptimal cs b r ω ω) ∧
    (ω < omega2 Ω cs b r → ∀ x : ℝ, IsCustomerOptimal cs b r ω x ↔ x = ω) ∧
    (0 < r → 0 < ω → ∀ x : ℝ, IsCustomerOptimal cs b r ω x →
      (0 < estReduction b ω x ↔ 0 < x)) := by
  have h7 : 0 < r → 0 < ω → ∀ x : ℝ, IsCustomerOptimal cs b r ω x →
      (0 < estReduction b ω x ↔ 0 < x) := fun hr0 hω x hx => est_pos hcs hr0 hω hx
  rcases hr.eq_or_lt with h0 | hr0
  · subst h0
    have e1 : omega1 Ω cs b 0 = min b (2 * Ω) := by
      rw [omega1, if_pos ⟨by simp [hb], by simp; linarith⟩, omegaB]
      congr 1; field_simp; ring
    have e2 : omega2 Ω cs b 0 = 0 := by
      rw [omega2, if_pos (by simp; linarith), omegaA]; simp
    have hz := iff_of_strict hω0 (strict_zero_r (b := b) (ω := ω) hcs)
    rw [e1, e2, zero_div]
    refine ⟨⟨le_min hb (by linarith), le_rfl⟩, fun _ => hz, fun _ _ => (hz 0).2 rfl,
      fun _ _ => ⟨hω0, hz⟩, fun h => ?_, fun h => absurd h (not_lt.2 hω0), h7⟩
    have : ω = 0 := le_antisymm h hω0
    subst this; exact (hz 0).2 rfl
  set a := r / cs with ha_def
  have ha : r = cs * a := by rw [ha_def]; field_simp
  have ha0 : 0 < a := div_pos hr0 hcs
  set w := omegaA cs b r with hw_def
  have hw0 : 0 ≤ w := Real.sqrt_nonneg _
  have hw2 : w ^ 2 = 2 * b * a := by
    rw [hw_def, omegaA, Real.sq_sqrt (by positivity), ha_def]; ring
  have hlt_w : ∀ ω, 0 ≤ ω → ω < w → cs * ω ^ 2 < 2 * b * r := by
    intro ω h0 h; rw [ha]; nlinarith [mul_lt_mul_of_pos_left (pow_lt_pow_left₀ h h0 two_ne_zero) hcs]
  have hle_w : ∀ ω, 0 ≤ ω → ω ≤ w → cs * ω ^ 2 ≤ 2 * b * r := by
    intro ω h0 h; rw [ha]; nlinarith [mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h0 h 2) hcs.le]
  have hgt_w : ∀ ω, w < ω → 2 * b * r < cs * ω ^ 2 := by
    intro ω h; rw [ha]; nlinarith [mul_lt_mul_of_pos_left (pow_lt_pow_left₀ h hw0 two_ne_zero) hcs]
  have hge_w : ∀ ω, w ≤ ω → 2 * b * r ≤ cs * ω ^ 2 := by
    intro ω h; rw [ha]; nlinarith [mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hw0 h 2) hcs.le]
  -- `x ≤ w` from `x² ≤ w²`
  have le_w : ∀ x, x ^ 2 ≤ 2 * b * a → x ≤ w := by
    intro x hx
    rw [← hw2] at hx
    exact abs_le_of_sq_le_sq' hx hw0 |>.2
  by_cases hbr : r / (2 * cs) ≤ b ∧ r / cs ≤ 2 * Ω
  · have hab : a ≤ 2 * b := by
      have := hbr.1; rw [div_le_iff₀ (by positivity)] at this; rw [ha] at this; nlinarith
    have ha2 : a ≤ 2 * Ω := hbr.2
    have haw : a ≤ w := le_w a (by nlinarith)
    have hB : omegaB cs b r = b + a / 2 := by
      rw [omegaB, ha]; field_simp; ring
    have e1 : omega1 Ω cs b r = min (b + a / 2) (2 * Ω) := by rw [omega1, if_pos hbr, hB]
    have e2 : omega2 Ω cs b r = a := by
      rw [omega2, if_pos ha2, ← hw_def, min_eq_right haw]
    rw [e1, e2]
    refine ⟨⟨le_min (by linarith) ha2, min_le_min_right _ (by linarith)⟩, fun h => ?_,
      fun h1 h2 => ?_, fun h1 h2 => ?_, fun h => ?_, fun h => ?_, h7⟩
    · have : b + a / 2 < ω := by
        rcases le_total (b + a / 2) (2 * Ω) with hh | hh
        · rwa [min_eq_left hh] at h
        · rw [min_eq_right hh] at h; linarith
      exact iff_of_strict hω0 (strict_zero_B hcs ha hr0 (by linarith))
    · have : ω = b + a / 2 := by
        rcases le_total (b + a / 2) (2 * Ω) with hh | hh
        · rwa [min_eq_left hh] at h1
        · rw [min_eq_right hh] at h1 h2; linarith
      exact weak_zero_B hcs ha ha0.le hω0 (by linarith)
    · refine ⟨h1.le, iff_of_strict h1.le (strict_a hcs ha hr0 h1 ?_)⟩
      linarith [min_le_left (b + a / 2) (2 * Ω)]
    · exact weak_omega hcs hb (by rw [ha]; nlinarith) (hle_w ω hω0 (h.trans haw))
    · exact iff_of_strict le_rfl (strict_omega hcs hb (by rw [ha]; nlinarith)
        (hlt_w ω hω0 (lt_of_lt_of_le h haw)))
  · have e1 : omega1 Ω cs b r = min w (2 * Ω) := by rw [omega1, if_neg hbr]
    rcases le_or_gt a (2 * Ω) with ha2 | ha2
    · have hab : 2 * b < a := by
        by_contra hh; have hh := not_lt.1 hh
        apply hbr; refine ⟨?_, ha2⟩
        rw [div_le_iff₀ (by positivity), ha]; nlinarith
      have hwa : w < a := by nlinarith
      have hbw : b ≤ w := le_w b (by nlinarith)
      have e1' : omega1 Ω cs b r = w := by rw [e1, min_eq_left (by linarith)]
      have e2 : omega2 Ω cs b r = w := by
        rw [omega2, if_pos ha2, ← hw_def, min_eq_left hwa.le]
      rw [e1', e2]
      refine ⟨⟨le_rfl, (min_le_left _ _).trans hbw⟩, fun h => ?_,
        fun h1 _ => ?_, fun h1 h2 => absurd (h1.trans h2) (lt_irrefl _), fun h => ?_,
        fun h => ?_, h7⟩
      · rcases le_or_gt ω a with hωa | hωa
        · exact iff_of_strict hω0 (strict_zero_A hcs ha hω0 hωa (hgt_w ω h))
        · exact iff_of_strict hω0 (strict_zero_B hcs ha hr0 (by linarith))
      · exact weak_zero_A hcs ha hω0 (by linarith) (hge_w ω h1.ge)
      · exact weak_omega hcs hb (by rw [ha]; nlinarith) (hle_w ω hω0 h)
      · exact iff_of_strict le_rfl (strict_omega hcs hb (by rw [ha]; nlinarith)
          (hlt_w ω hω0 h))
    · have e2 : omega2 Ω cs b r = min w (2 * Ω) := by
        rw [omega2, if_neg (not_le.2 ha2)]
      have hωa : ω < a := by linarith
      rw [e1, e2]
      have hmw : min b (2 * Ω) ≤ w := by
        apply le_w
        have h1 := min_le_left b (2 * Ω)
        have h2 := min_le_right b (2 * Ω)
        have h3 : 0 ≤ min b (2 * Ω) := le_min hb (by linarith)
        nlinarith
      refine ⟨⟨le_rfl, le_min hmw (min_le_right _ _)⟩, fun h => ?_,
        fun h1 h2 => ?_, fun h1 h2 => absurd (h1.trans h2) (lt_irrefl _), fun h => ?_,
        fun h => ?_, h7⟩
      · have : w < ω := by
          rcases le_total w (2 * Ω) with hh | hh
          · rwa [min_eq_left hh] at h
          · rw [min_eq_right hh] at h; linarith
        exact iff_of_strict hω0 (strict_zero_A hcs ha hω0 hωa.le (hgt_w ω this))
      · have : ω = w := by
          rcases le_total w (2 * Ω) with hh | hh
          · rwa [min_eq_left hh] at h1
          · rw [min_eq_right hh] at h1 h2; linarith
        exact weak_zero_A hcs ha hω0 hωa.le (hge_w ω this.ge)
      · exact weak_omega hcs hb (by rw [ha]; nlinarith)
          (hle_w ω hω0 (h.trans (min_le_left _ _)))
      · exact iff_of_strict le_rfl (strict_omega hcs hb (by rw [ha]; nlinarith)
          (hlt_w ω hω0 (lt_of_lt_of_le h (min_le_left _ _))))
