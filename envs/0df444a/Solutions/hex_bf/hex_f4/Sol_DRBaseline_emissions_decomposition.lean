-- Prove2me | solution 1 for DRBaseline.emissions_decomposition
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-06T23:24:56.05391+00:00
-- url     : https://prove2.me/submissions/fb5b0635-2d46-4053-b9de-5307c9609b1c

import Mathlib
import Definitions.hex_0a.hex_56.Def_DRBaseline_IsBestResponse
import Definitions.hex_22.hex_0a.Def_DRBaseline_omegaA
import Definitions.hex_57.hex_a9.Def_DRBaseline_demandReduction
import Definitions.hex_7a.hex_97.Def_DRBaseline_noProgramEmissions
import Definitions.hex_76.hex_57.Def_DRBaseline_totalEmissions

open MeasureTheory Set

namespace DRBaselineED

open DRBaseline

lemma uniq {cs b r ω x y : ℝ} (hx : IsCustomerOptimal cs b r ω x) (hy : y ≤ ω)
    (h : ∀ s', s' ≤ ω → s' ≠ y → customerObj cs b r ω s' < customerObj cs b r ω y) :
    x = y := by
  by_contra hne
  have h1 := h x hx.1 hne
  have h2 := hx.2 y hy
  linarith

/-- Below `r/c_s` and `ω_A` the customer shifts all of `ω`. -/
lemma opt_omega {cs b r ω x : ℝ} (hcs : 0 < cs) (hb : 0 ≤ b)
    (hx : IsCustomerOptimal cs b r ω x) (h1 : cs * ω < r) (h2 : cs * ω ^ 2 < 2 * b * r) :
    x = ω := by
  apply uniq hx le_rfl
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

/-- Between `r/c_s` and `ω_B` the customer shifts `r/c_s`. -/
lemma opt_a {cs b r ω x a : ℝ} (hcs : 0 < cs) (ha : r = cs * a) (hr : 0 < r)
    (hx : IsCustomerOptimal cs b r ω x) (h1 : a < ω) (h2 : 2 * ω < 2 * b + a) : x = a := by
  have ha0 : 0 < a := by
    by_contra h; have h := not_lt.1 h; nlinarith
  apply uniq hx h1.le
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

/-- Above `ω_B` the customer shifts nothing. -/
lemma opt_zero_B {cs b r ω x a : ℝ} (hcs : 0 < cs) (ha : r = cs * a) (hr : 0 < r)
    (hω : 0 ≤ ω) (hx : IsCustomerOptimal cs b r ω x) (h : 2 * b + a < 2 * ω) : x = 0 := by
  have ha0 : 0 < a := by
    by_contra h; have h := not_lt.1 h; nlinarith
  apply uniq hx hω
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

/-- Above `ω_A`, while `ω ≤ r/c_s`, the customer shifts nothing. -/
lemma opt_zero_A {cs b r ω x a : ℝ} (hcs : 0 < cs) (ha : r = cs * a)
    (hω : 0 ≤ ω) (hωa : ω ≤ a) (hx : IsCustomerOptimal cs b r ω x)
    (h : 2 * b * r < cs * ω ^ 2) : x = 0 := by
  apply uniq hx hω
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

/-- With no rebate the customer shifts nothing. -/
lemma opt_zero_r {cs b ω x : ℝ} (hcs : 0 < cs) (hω : 0 ≤ ω)
    (hx : IsCustomerOptimal cs b 0 ω x) : x = 0 := by
  apply uniq hx hω
  intro s' _ hne
  unfold customerObj estReduction
  have : 0 < s' ^ 2 := by positivity
  nlinarith

lemma piece {f g : ℝ → ℝ} (hg : Continuous g) {u v : ℝ} (huv : u ≤ v)
    (h : ∀ x ∈ Ioo u v, f x = g x) : IntervalIntegrable f volume u v := by
  have e : EqOn f g (Ioo u v) := h
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le huv]
  exact ((intervalIntegrable_iff_integrableOn_Ioo_of_le huv).1
    (hg.intervalIntegrable u v)).congr_fun e.symm measurableSet_Ioo

lemma three {f : ℝ → ℝ} {p q L c : ℝ} (h0p : 0 ≤ p) (hpq : p ≤ q) (hqL : q ≤ L)
    (h1 : ∀ x ∈ Ioo 0 p, f x = x) (h2 : ∀ x ∈ Ioo p q, f x = c)
    (h3 : ∀ x ∈ Ioo q L, f x = 0) : IntervalIntegrable f volume 0 L :=
  (piece (g := fun x => x) continuous_id h0p h1).trans
    ((piece continuous_const hpq h2).trans (piece continuous_const hqL h3))

/-- A best-response selection is integrable in `ω` over `[0, 2Ω]`. -/
lemma integrable_s (Ω cs : ℝ) (hΩ : 0 < Ω) (hcs : 0 < cs) (s : ℝ → ℝ → ℝ → ℝ)
    (hs : IsBestResponse Ω cs s) (b r : ℝ) (hb : 0 ≤ b) (hr : 0 ≤ r) :
    IntervalIntegrable (s b r) volume 0 (2 * Ω) := by
  have hopt : ∀ ω ∈ Ioo 0 (2 * Ω), IsCustomerOptimal cs b r ω (s b r ω) :=
    fun ω hω => hs b r ω hb hr hω.1.le hω.2.le
  rcases hr.eq_or_lt with h0 | hr0
  · subst h0
    exact three (f := s b 0) (p := 0) (q := 0) (L := 2 * Ω) (c := 0) le_rfl le_rfl
      (by linarith) (fun x hx => absurd hx.2 (not_lt.2 hx.1.le))
      (fun x hx => absurd hx.2 (not_lt.2 hx.1.le))
      (fun ω hω => opt_zero_r hcs hω.1.le (hopt ω hω))
  set a := r / cs with ha_def
  have ha : r = cs * a := by rw [ha_def]; field_simp
  have ha0 : 0 < a := div_pos hr0 hcs
  by_cases hbr : r / (2 * cs) ≤ b ∧ r / cs ≤ 2 * Ω
  · have hab : a ≤ 2 * b := by
      have := hbr.1; rw [div_le_iff₀ (by positivity)] at this; rw [ha] at this; nlinarith
    have ha2 : a ≤ 2 * Ω := hbr.2
    have h1 : ∀ ω ∈ Ioo 0 a, s b r ω = ω := fun ω hω =>
      opt_omega hcs hb (hopt ω ⟨hω.1, by linarith [hω.2]⟩) (by rw [ha]; nlinarith [hω.2])
        (by
          have h3 : ω ^ 2 < a * a := by nlinarith [hω.1, hω.2]
          have h4 : a * a ≤ 2 * b * a := by nlinarith
          rw [ha]; nlinarith [mul_lt_mul_of_pos_left h3 hcs, mul_le_mul_of_nonneg_left h4 hcs.le])
    rcases lt_or_ge (b + a / 2) (2 * Ω) with hlt | hge
    · exact three (f := s b r) (c := a) ha0.le (by linarith : a ≤ b + a / 2) hlt.le h1
        (fun ω hω => opt_a hcs ha hr0 (hopt ω ⟨by linarith [hω.1], by linarith [hω.2]⟩)
          hω.1 (by linarith [hω.2]))
        (fun ω hω => opt_zero_B hcs ha hr0 (by linarith [hω.1])
          (hopt ω ⟨by linarith [hω.1], hω.2⟩) (by linarith [hω.1]))
    · exact three (f := s b r) (c := a) (L := 2 * Ω) ha0.le ha2 le_rfl h1
        (fun ω hω => opt_a hcs ha hr0 (hopt ω ⟨by linarith [hω.1], hω.2⟩)
          hω.1 (by linarith [hω.2]))
        (fun x hx => absurd hx.2 (not_lt.2 hx.1.le))
  · set w := omegaA cs b r with hw_def
    have hw0 : 0 ≤ w := Real.sqrt_nonneg _
    have hw2 : w ^ 2 = 2 * b * a := by
      rw [hw_def, omegaA, Real.sq_sqrt (by positivity), ha_def]; ring
    have hlt_w : ∀ ω, 0 ≤ ω → ω < w → cs * ω ^ 2 < 2 * b * r := by
      intro ω h0 h; rw [ha]; nlinarith [mul_lt_mul_of_pos_left (pow_lt_pow_left₀ h h0 two_ne_zero) hcs]
    have hgt_w : ∀ ω, w < ω → 2 * b * r < cs * ω ^ 2 := by
      intro ω h; rw [ha]; nlinarith [mul_lt_mul_of_pos_left (pow_lt_pow_left₀ h hw0 two_ne_zero) hcs]
    rcases lt_or_ge (2 * Ω) a with hbig | hsmall
    · have h1 : ∀ ω ∈ Ioo 0 (min w (2 * Ω)), s b r ω = ω := fun ω hω =>
        opt_omega hcs hb (hopt ω ⟨hω.1, lt_of_lt_of_le hω.2 (min_le_right _ _)⟩)
          (by rw [ha]; nlinarith [hω.2, min_le_right w (2 * Ω)])
          (hlt_w ω hω.1.le (lt_of_lt_of_le hω.2 (min_le_left _ _)))
      exact three (f := s b r) (c := 0) (le_min hw0 (by linarith)) le_rfl
        (min_le_right _ _) h1 (fun x hx => absurd hx.2 (not_lt.2 hx.1.le))
        (fun ω hω => by
          have hwω : w < ω := by
            rcases le_total w (2 * Ω) with h | h
            · rw [min_eq_left h] at hω; exact hω.1
            · rw [min_eq_right h] at hω; linarith [hω.1, hω.2]
          exact opt_zero_A hcs ha (by linarith [hω.1, min_le_left w (2 * Ω)])
            (by linarith [hω.2]) (hopt ω ⟨by linarith [hω.1], hω.2⟩) (hgt_w ω hwω))
    · have hab : 2 * b < a := by
        by_contra hh; have hh := not_lt.1 hh
        apply hbr; refine ⟨?_, hsmall⟩
        rw [div_le_iff₀ (by positivity), ha]; nlinarith
      have hwa : w < a := by nlinarith
      have h1 : ∀ ω ∈ Ioo 0 w, s b r ω = ω := fun ω hω =>
        opt_omega hcs hb (hopt ω ⟨hω.1, by linarith [hω.2]⟩)
          (by rw [ha]; nlinarith [hω.2]) (hlt_w ω hω.1.le hω.2)
      exact three (f := s b r) (c := 0) (L := 2 * Ω) hw0 le_rfl (by linarith) h1
        (fun x hx => absurd hx.2 (not_lt.2 hx.1.le))
        (fun ω hω => by
          rcases le_or_gt ω a with hωa | hωa
          · exact opt_zero_A hcs ha (by linarith [hω.1]) hωa
              (hopt ω ⟨by linarith [hω.1], hω.2⟩) (hgt_w ω hω.1)
          · exact opt_zero_B hcs ha hr0 (by linarith [hω.1])
              (hopt ω ⟨by linarith [hω.1], hω.2⟩) (by linarith))

/-- The inner `φ` integral of the program branch. -/
lemma inner_phi (Φ ehg elg ω x : ℝ) (hΦ : 0 < Φ) :
    ∫ φ in (0 : ℝ)..2 * Φ, (ehg * (ω - x) + elg * (φ + x)) / (2 * Φ) =
      ehg * ω + elg * Φ + (elg - ehg) * x := by
  rw [intervalIntegral.integral_div]
  have : (fun φ => ehg * (ω - x) + elg * (φ + x)) =
      fun φ => (ehg * (ω - x) + elg * x) + elg * φ := by funext φ; ring
  rw [this, intervalIntegral.integral_add intervalIntegrable_const
    (Continuous.intervalIntegrable (by fun_prop) _ _), intervalIntegral.integral_const_mul,
    integral_id, intervalIntegral.integral_const, smul_eq_mul]
  field_simp; ring

end DRBaselineED

open DRBaseline DRBaselineED in
theorem solution (ρ Ω Λ Φ cs ehg elg : ℝ) (hΩ : 0 < Ω) (hΛ : 0 < Λ)
    (hΛΩ : Λ < Ω) (hΦ : 0 < Φ) (hcs : 0 < cs) (hρ : 0 < ρ) (hρ1 : ρ ≤ 1)
    (s : ℝ → ℝ → ℝ → ℝ) (hs : IsBestResponse Ω cs s) (b r : ℝ) (hb : 0 ≤ b) (hr : 0 ≤ r) :
    totalEmissions ρ Ω Λ Φ ehg elg s b r =
      noProgramEmissions ρ Ω Λ Φ ehg elg - (ehg - elg) * demandReduction Ω ρ s b r := by
  have hI := integrable_s Ω cs hΩ hcs s hs b r hb hr
  unfold totalEmissions noProgramEmissions demandReduction
  simp_rw [inner_phi Φ ehg elg _ _ hΦ]
  have h2 : ∀ l : ℝ, ∫ φ in (0 : ℝ)..2 * Φ, (elg * l + elg * φ) / (2 * Φ) = elg * l + elg * Φ := by
    intro l
    have := inner_phi Φ 0 elg 0 l hΦ
    simp only [zero_mul, zero_add, sub_zero] at this
    rw [add_comm (elg * l), ← this]; congr 1; funext φ; ring
  simp_rw [h2, intervalIntegral.integral_div]
  rw [intervalIntegral.integral_add
      (Continuous.intervalIntegrable (by fun_prop) _ _) (hI.const_mul (elg - ehg)),
    intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) _ _)
      intervalIntegrable_const,
    intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) _ _)
      intervalIntegrable_const]
  simp only [intervalIntegral.integral_const_mul, intervalIntegral.integral_const, smul_eq_mul]
  have hid : ∀ c u : ℝ, ∫ x in (0 : ℝ)..u, c * x = c * (u ^ 2 / 2) := fun c u => by
    rw [intervalIntegral.integral_const_mul, integral_id]; ring
  rw [hid, hid]
  field_simp
  ring
