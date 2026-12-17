-- Prove2me | solution 1 for Young.Hybrid.archSep
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-17T17:19:10.718378+00:00
-- url     : https://prove2.me/submissions/eac26341-2ae1-4046-8b5d-15f0bfc8d383

/-
Copyright 2026 Rasmus Rahbek Østergaard and contributors. Licensed under the Apache License 2.0.
-/
import Definitions.hex_21.hex_9f.Def_Young_Hybrid_ArchSep
import Definitions.hex_94.hex_be.Def_Young_Hybrid_GammaDeriv
import Definitions.hex_eb.hex_58.Def_Young_Hybrid_GammaFactor
import Definitions.hex_62.hex_ba.Def_Young_Hybrid_GammaRatio
import Definitions.hex_26.hex_94.Def_Young_Hybrid_Separation
import Theorems.hex_e8.hex_6d.Thm_Young_Hybrid_contDiff_gfLoc
import Theorems.hex_88.hex_b0.Thm_Young_Hybrid_gammaFac_deriv_bounds
import Theorems.hex_c2.hex_8a.Thm_Young_Hybrid_hasDerivAt_gammaFac
import Theorems.hex_0e.hex_21.Thm_Young_Hybrid_hasDerivAt_gammaFac_mul_gfL
import Theorems.hex_0b.hex_1f.Thm_Young_Hybrid_norm_fourier_le_integral_norm
import Theorems.hex_bd.hex_d6.Thm_Young_Hybrid_scaled_vanish
import Mathlib

/-!
# Archimedean separation of variables (Theorem 1.5, stage A2: Young's Lemma 4.3)

For a smooth bump `φ` supported in `[-2, 2]`, `T′ ≥ 1` with `T′ ≤ 2(1 + T′|x|)` on the support
(so `|r| ≍ T′` there, or `T′ = 1`), and `s = σ + iy` with `0 < σ₀ ≤ σ ≤ 1/2`, the function
`f(r) = γ_s(r) φ(r/T′)` is the inverse Fourier transform of `η = 𝓕 f`, and
`∫ |η| ≤ C M_φ (1 + |y|)^5 (T′)^{2σ - 1}` (`archSep`). Here `M_φ` bounds `φ, φ′, φ″`.

Proof: `|η(u)| ≤ ∫|f|` and `(2πu)²|η(u)| ≤ ∫|f″|`, so `(1 + (T′u)²)|η(u)| ≤ ∫|f| + T′²∫|f″|`;
integrate `(1 + (T′u)²)⁻¹`. The derivative bounds come from `gammaFac_deriv_bounds`.
-/

open MeasureTheory Set Complex FourierTransform Filter Topology
open scoped ContDiff

namespace Young.Hybrid

/-! ### Smoothness of `r ↦ γ_s(r)` -/





/-! ### `L¹` bound for the Fourier transform from two derivatives -/

theorem fourier_L1 {f : ℝ → ℂ} (hf : ContDiff ℝ 2 f)
    (hint : ∀ k ≤ 2, Integrable (iteratedDeriv k f)) (hF : Integrable (𝓕 f)) {a b L : ℝ}
    (hL : 0 < L) (ha : ∫ v, ‖f v‖ ≤ a) (hb : ∫ v, ‖iteratedDeriv 2 f v‖ ≤ b) :
    ∫ u, ‖𝓕 f u‖ ≤ (a + L ^ 2 * b) * Real.pi / L := by
  have hpt : ∀ u, ‖𝓕 f u‖ ≤ (a + L ^ 2 * b) * (1 + (L * u) ^ 2)⁻¹ := by
    intro u
    have h0 : ‖𝓕 f u‖ ≤ a := (Young.Hybrid.norm_fourier_le_integral_norm f u).trans ha
    have h2 : (2 * Real.pi * |u|) ^ 2 * ‖𝓕 f u‖ ≤ b := by
      calc _ = ‖𝓕 (iteratedDeriv 2 f) u‖ := by
            rw [Real.fourier_iteratedDeriv hf (fun k hk ↦ hint k (mod_cast hk)) le_rfl,
              norm_smul, norm_pow]
            simp [abs_of_nonneg Real.pi_nonneg]
        _ ≤ ∫ v, ‖iteratedDeriv 2 f v‖ := Young.Hybrid.norm_fourier_le_integral_norm _ u
        _ ≤ b := hb
    have hu : u ^ 2 * ‖𝓕 f u‖ ≤ b := by
      have e : (2 * Real.pi * |u|) ^ 2 = 4 * Real.pi ^ 2 * u ^ 2 := by
        rw [mul_pow, sq_abs]; ring
      rw [e] at h2
      have hπ : 1 ≤ 4 * Real.pi ^ 2 := by nlinarith [Real.pi_gt_three]
      nlinarith [norm_nonneg (𝓕 f u), sq_nonneg u, mul_nonneg (sq_nonneg u) (norm_nonneg (𝓕 f u))]
    rw [← div_eq_mul_inv, le_div_iff₀ (by positivity)]
    have e : ‖𝓕 f u‖ * (1 + (L * u) ^ 2) = ‖𝓕 f u‖ + L ^ 2 * (u ^ 2 * ‖𝓕 f u‖) := by ring
    rw [e]
    have := mul_le_mul_of_nonneg_left hu (by positivity : (0 : ℝ) ≤ L ^ 2)
    linarith
  have hab : 0 ≤ a + L ^ 2 * b := (norm_nonneg _).trans (hpt 0) |>.trans (by simp)
  have hg : Integrable fun u : ℝ ↦ (a + L ^ 2 * b) * (1 + (L * u) ^ 2)⁻¹ :=
    (integrable_inv_one_add_sq.comp_mul_left' hL.ne').const_mul _
  calc ∫ u, ‖𝓕 f u‖ ≤ ∫ u, (a + L ^ 2 * b) * (1 + (L * u) ^ 2)⁻¹ :=
        integral_mono hF.norm hg hpt
    _ = (a + L ^ 2 * b) * (|L⁻¹| * Real.pi) := by
        rw [integral_const_mul, Measure.integral_comp_mul_left (fun x : ℝ ↦ (1 + x ^ 2)⁻¹) L,
          integral_univ_inv_one_add_sq, smul_eq_mul]
    _ = (a + L ^ 2 * b) * Real.pi / L := by
        rw [abs_of_pos (inv_pos.mpr hL)]; field_simp

theorem integral_norm_le_of_ite {g : ℝ → ℂ} {R M : ℝ} (hR : 0 ≤ R)
    (h : ∀ r, ‖g r‖ ≤ if |r| ≤ R then M else 0) : ∫ r, ‖g r‖ ≤ 2 * R * M := by
  have hind : ∀ r, (if |r| ≤ R then M else 0) = (Icc (-R) R).indicator (fun _ ↦ M) r := by
    intro r
    by_cases hr : |r| ≤ R
    · rw [if_pos hr, indicator_of_mem (show r ∈ Icc (-R) R from abs_le.mp hr)]
    · rw [if_neg hr, indicator_of_notMem (show r ∉ Icc (-R) R from fun h ↦ hr (abs_le.mpr h))]
  have hint : Integrable ((Icc (-R) R).indicator (fun _ : ℝ ↦ M)) :=
    (continuous_const.integrableOn_Icc).integrable_indicator measurableSet_Icc
  calc ∫ r, ‖g r‖ ≤ ∫ r, (Icc (-R) R).indicator (fun _ ↦ M) r :=
        integral_mono_of_nonneg (Eventually.of_forall fun r ↦ norm_nonneg _) hint
          (Eventually.of_forall fun r ↦ (h r).trans (le_of_eq (hind r)))
    _ = 2 * R * M := by
        rw [integral_indicator_const _ measurableSet_Icc, Real.volume_real_Icc_of_le (by linarith),
          smul_eq_mul]
        ring

/-! ### The localized gamma factor -/







theorem hasDerivAt_scaled {φ : ℝ → ℝ} (hφ : Differentiable ℝ φ) (T' r : ℝ) :
    HasDerivAt (fun r : ℝ ↦ (φ (r / T') : ℂ)) ((deriv φ (r / T') / T' : ℝ) : ℂ) r := by
  have := ((hφ (r / T')).hasDerivAt.comp r ((hasDerivAt_id r).div_const T')).ofReal_comp
  convert this using 2 <;> first | rfl | ring

theorem hasDerivAt_gfLoc {s : ℂ} (h0 : 0 < s.re) (h1 : s.re < 1) {φ : ℝ → ℝ}
    (hφ : ContDiff ℝ ∞ φ) (T' r : ℝ) : HasDerivAt (gfLoc s φ T') (gfLoc1 s φ T' r) r := by
  have := (hasDerivAt_gammaFac h0 h1 r).mul (hasDerivAt_scaled (hφ.differentiable (by simp)) T' r)
  exact this

theorem hasDerivAt_gfLoc1 {s : ℂ} (h0 : 0 < s.re) (h1 : s.re < 1) {φ : ℝ → ℝ}
    (hφ : ContDiff ℝ ∞ φ) (T' r : ℝ) : HasDerivAt (gfLoc1 s φ T') (gfLoc2 s φ T' r) r := by
  have hd : Differentiable ℝ φ := hφ.differentiable (by simp)
  have hd' : Differentiable ℝ (deriv φ) :=
    (hφ.iterate_deriv 1).differentiable (by simp)
  have A := (hasDerivAt_gammaFac_mul_gfL h0 h1 r).mul (hasDerivAt_scaled hd T' r)
  have B := (hasDerivAt_gammaFac h0 h1 r).mul ((hasDerivAt_scaled hd' T' r).div_const (T' : ℂ))
  have := A.add B
  convert this using 1
  all_goals try (with_reducible_and_instances rfl)
  · ext x; simp only [gfLoc1, Pi.add_apply, Pi.mul_apply]; push_cast; ring
  · simp only [gfLoc2]; push_cast; ring



theorem deriv_gfLoc {s : ℂ} (h0 : 0 < s.re) (h1 : s.re < 1) {φ : ℝ → ℝ}
    (hφ : ContDiff ℝ ∞ φ) (T' : ℝ) :
    iteratedDeriv 1 (gfLoc s φ T') = gfLoc1 s φ T' ∧
    iteratedDeriv 2 (gfLoc s φ T') = gfLoc2 s φ T' := by
  have e1 : deriv (gfLoc s φ T') = gfLoc1 s φ T' := by
    ext r; exact (hasDerivAt_gfLoc h0 h1 hφ T' r).deriv
  have e2 : deriv (gfLoc1 s φ T') = gfLoc2 s φ T' := by
    ext r; exact (hasDerivAt_gfLoc1 h0 h1 hφ T' r).deriv
  refine ⟨by rw [iteratedDeriv_one, e1], ?_⟩
  rw [iteratedDeriv_succ, iteratedDeriv_one, e1, e2]

/-! ### Pointwise bounds -/



theorem rpow_loc_le {σ r T' : ℝ} (h0 : 0 ≤ σ) (h2 : σ ≤ 1 / 2) (hT : 1 ≤ T')
    (hQ : T' ≤ 2 * (1 + |r|)) : (1 + |r|) ^ (2 * σ - 1) ≤ 2 * T' ^ (2 * σ - 1) := by
  have hT0 : 0 < T' := by linarith
  have h1 : (1 + |r|) ^ (2 * σ - 1) ≤ (T' / 2) ^ (2 * σ - 1) :=
    Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) (by linarith)
  rw [Real.div_rpow hT0.le (by norm_num)] at h1
  have h2' : (1 / 2 : ℝ) ≤ 2 ^ (2 * σ - 1) := by
    have := Real.rpow_le_rpow_of_exponent_le (x := 2) (by norm_num) (show (-1 : ℝ) ≤ 2 * σ - 1 by
      linarith)
    rwa [Real.rpow_neg_one, ← one_div] at this
  have hp : 0 < T' ^ (2 * σ - 1) := Real.rpow_pos_of_pos hT0 _
  refine h1.trans ?_
  rw [div_le_iff₀ (by linarith)]
  nlinarith

theorem loc_alg {g0 g1 g2 p0 p1 p2 K G Q T' M : ℝ} (hT : 1 ≤ T') (hQ : T' ≤ 2 * Q)
    (hK : 0 ≤ K) (hG : 0 ≤ G) (hM : 0 ≤ M) (hg0 : 0 ≤ g0) (hg1 : 0 ≤ g1) (hg2 : 0 ≤ g2)
    (hp0 : 0 ≤ p0) (hp1 : 0 ≤ p1) (hp2 : 0 ≤ p2)
    (h0 : g0 ≤ K * G) (h1 : g1 ≤ K * G / Q) (h2 : g2 ≤ K * G / Q ^ 2)
    (q0 : p0 ≤ M) (q1 : p1 ≤ M / T') (q2 : p2 ≤ M / T' ^ 2) :
    g2 * p0 + 2 * (g1 * p1) + g0 * p2 ≤ 9 * K * G * M / T' ^ 2 := by
  have hT0 : 0 < T' := by linarith
  have hQ0 : 0 < Q := by linarith
  have e1 : K * G / Q ≤ 2 * K * G / T' := by
    rw [div_le_div_iff₀ hQ0 hT0]; nlinarith [mul_nonneg hK hG]
  have e2 : K * G / Q ^ 2 ≤ 4 * K * G / T' ^ 2 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have : T' ^ 2 ≤ 4 * Q ^ 2 := by nlinarith
    nlinarith [mul_nonneg hK hG]
  have a2 : g2 * p0 ≤ 4 * K * G / T' ^ 2 * M := mul_le_mul (h2.trans e2) q0 hp0 (by positivity)
  have a1 : g1 * p1 ≤ 2 * K * G / T' * (M / T') := mul_le_mul (h1.trans e1) q1 hp1 (by positivity)
  have a0 : g0 * p2 ≤ K * G * (M / T' ^ 2) := mul_le_mul h0 q2 hp2 (by positivity)
  have : 9 * K * G * M / T' ^ 2 =
      4 * K * G / T' ^ 2 * M + 2 * (2 * K * G / T' * (M / T')) + K * G * (M / T' ^ 2) := by
    field_simp; ring
  linarith

/-! ### Lemma 4.3′ -/



end Young.Hybrid



open MeasureTheory Set Complex FourierTransform Filter Topology
open scoped ContDiff
open Young
open Young.Hybrid

/-- **Archimedean separation of variables** (Young, Lemma 4.3, in the `L¹` form used later).
For `0 < σ₀ ≤ σ ≤ 1/2`, a smooth `φ` with `|φ|, |φ′|, |φ″| ≤ M_φ`, supported where `|x| ≤ 2`
and `T′ ≤ 2(1 + T′|x|)`, and `T′ ≥ 1`, the function `f(r) = γ_s(r) φ(r/T′)` satisfies
`f(r) = ∫ e(ur) 𝓕f(u) du` with `∫ |𝓕f| ≤ C M_φ (1 + |y|)^5 (T′)^{2σ-1}`. -/
theorem solution {σ₀ : ℝ} (hσ₀ : 0 < σ₀) (hσ₀2 : σ₀ ≤ 1 / 2) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (φ : ℝ → ℝ) (Mφ T' σ y : ℝ), ContDiff ℝ ∞ φ →
      (∀ x, |φ x| ≤ Mφ ∧ |deriv φ x| ≤ Mφ ∧ |deriv (deriv φ) x| ≤ Mφ) →
      (∀ x ∈ tsupport φ, |x| ≤ 2 ∧ T' ≤ 2 * (1 + T' * |x|)) → 1 ≤ T' → σ₀ ≤ σ → σ ≤ 1 / 2 →
      Integrable (𝓕 (gfLoc (σ + y * Complex.I) φ T')) ∧
      (∀ r, gfLoc (σ + y * Complex.I) φ T' r =
        ∫ u, 𝐞 (inner ℝ u r) • 𝓕 (gfLoc (σ + y * Complex.I) φ T') u) ∧
      ∫ u, ‖𝓕 (gfLoc (σ + y * Complex.I) φ T') u‖ ≤
        C * Mφ * (1 + |y|) ^ 5 * T' ^ (2 * σ - 1) := by
  obtain ⟨C1, hC1, hB⟩ := gammaFac_deriv_bounds hσ₀ hσ₀2
  refine ⟨80 * Real.pi * C1, by positivity, fun φ Mφ T' σ y hφ hM hsupp hT h1 h2 ↦ ?_⟩
  set s : ℂ := σ + y * Complex.I with hs
  have hs0 : 0 < s.re := by simp [s]; linarith
  have hs1 : s.re < 1 := by simp [s]; linarith
  have hT0 : 0 < T' := by linarith
  have hM0 : 0 ≤ Mφ := (abs_nonneg _).trans (hM 0).1
  set f := gfLoc s φ T' with hf
  have hc : ContDiff ℝ ∞ f := contDiff_gfLoc hs0 hs1 hφ T'
  -- support
  have hsup : ∀ r, r / T' ∈ tsupport φ → |r| ≤ 2 * T' ∧ T' ≤ 2 * (1 + |r|) := by
    intro r hr
    obtain ⟨a, b⟩ := hsupp _ hr
    rw [abs_div, abs_of_pos hT0, div_le_iff₀ hT0] at a
    rw [abs_div, abs_of_pos hT0, mul_div_cancel₀ _ hT0.ne'] at b
    exact ⟨by linarith, b⟩
  have hcs : HasCompactSupport f := by
    refine HasCompactSupport.intro (isCompact_Icc (a := -(2 * T')) (b := 2 * T')) fun r hr ↦ ?_
    have hr' : r / T' ∉ tsupport φ := fun h ↦ hr (abs_le.mp (hsup r h).1)
    simp [f, gfLoc, (scaled_vanish hr').1]
  -- Fourier inversion via the Schwartz class
  have hF : Integrable (𝓕 f) := by
    have := (𝓕 (hcs.toSchwartzMap hc)).integrable (μ := volume)
    rwa [SchwartzMap.fourier_coe] at this
  have hinv : ∀ r, f r = ∫ u, 𝐞 (inner ℝ u r) • 𝓕 f u := by
    intro r
    have := (hc.continuous).fourierInv_fourier_eq (hcs.toSchwartzMap hc).integrable hF
    rw [← Real.fourierInv_eq, this]
  refine ⟨hF, hinv, ?_⟩
  -- derivatives
  obtain ⟨d1, d2⟩ := deriv_gfLoc hs0 hs1 hφ T'
  have hcs1 : HasCompactSupport (deriv f) := hcs.deriv
  have hcs2 : HasCompactSupport (deriv (deriv f)) := hcs1.deriv
  have hint : ∀ k ≤ 2, Integrable (iteratedDeriv k f) := by
    intro k hk
    have hck := hc.continuous_iteratedDeriv k (by exact_mod_cast le_top)
    refine hck.integrable_of_hasCompactSupport ?_
    interval_cases k
    · simpa using hcs
    · simpa [iteratedDeriv_one] using hcs1
    · rw [iteratedDeriv_succ, iteratedDeriv_one]; exact hcs2
  -- pointwise bounds
  set P := 1 + |y|
  set E := T' ^ (2 * σ - 1)
  have hE : 0 < E := Real.rpow_pos_of_pos hT0 _
  have hP : 1 ≤ P := by linarith [abs_nonneg y]
  have pt0 : ∀ r, ‖f r‖ ≤ if |r| ≤ 2 * T' then 2 * C1 * Mφ * P ^ 5 * E else 0 := by
    intro r
    by_cases hr : r / T' ∈ tsupport φ
    · obtain ⟨hr1, hr2⟩ := hsup r hr
      rw [if_pos hr1]
      obtain ⟨b0, -, -⟩ := hB σ y r h1 h2
      have hG := rpow_loc_le (by linarith) h2 hT hr2
      simp only [f, gfLoc, norm_mul, Complex.norm_real, Real.norm_eq_abs]
      calc ‖gammaFac s r‖ * |φ (r / T')| ≤ (C1 * P ^ 5 * (1 + |r|) ^ (2 * σ - 1)) * Mφ :=
            mul_le_mul b0 (hM _).1 (abs_nonneg _) (by positivity)
        _ ≤ (C1 * P ^ 5 * (2 * E)) * Mφ := by gcongr
        _ = 2 * C1 * Mφ * P ^ 5 * E := by ring
    · have hz := (scaled_vanish hr).1
      simp only [f, gfLoc, hz, Complex.ofReal_zero, mul_zero, norm_zero]
      split_ifs <;> first | exact le_rfl | positivity
  have pt2 : ∀ r, ‖iteratedDeriv 2 f r‖ ≤
      if |r| ≤ 2 * T' then 18 * C1 * Mφ * P ^ 5 * E / T' ^ 2 else 0 := by
    intro r
    rw [d2]
    by_cases hr : r / T' ∈ tsupport φ
    · obtain ⟨hr1, hr2⟩ := hsup r hr
      rw [if_pos hr1]
      obtain ⟨b0, b1, b2⟩ := hB σ y r h1 h2
      have hG := rpow_loc_le (by linarith) h2 hT hr2
      have hn : ‖gfLoc2 s φ T' r‖ ≤ ‖gammaFac s r * (gfL s r ^ 2 + gfL' s r)‖ * |φ (r / T')| +
          2 * (‖gammaFac s r * gfL s r‖ * |deriv φ (r / T') / T'|) +
          ‖gammaFac s r‖ * |deriv (deriv φ) (r / T') / T' ^ 2| := by
        unfold gfLoc2
        refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add ?_ ?_)) ?_)
        · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        · rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_ofNat,
            mul_assoc]
        · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      refine hn.trans ?_
      have q1 : |deriv φ (r / T') / T'| ≤ Mφ / T' := by
        rw [abs_div, abs_of_pos hT0]; exact div_le_div_of_nonneg_right (hM _).2.1 hT0.le
      have q2 : |deriv (deriv φ) (r / T') / T' ^ 2| ≤ Mφ / T' ^ 2 := by
        rw [abs_div, abs_of_pos (pow_pos hT0 2)]
        exact div_le_div_of_nonneg_right (hM _).2.2 (pow_pos hT0 2).le
      have := loc_alg (K := C1 * P ^ 5) (G := (1 + |r|) ^ (2 * σ - 1)) (Q := 1 + |r|) hT hr2
        (by positivity) (by positivity) hM0 (norm_nonneg _) (norm_nonneg _) (norm_nonneg _)
        (abs_nonneg _) (abs_nonneg _) (abs_nonneg _) b0 b1 b2 (hM (r / T')).1 q1 q2
      refine this.trans ?_
      have : 9 * (C1 * P ^ 5) * (1 + |r|) ^ (2 * σ - 1) * Mφ / T' ^ 2 ≤
          9 * (C1 * P ^ 5) * (2 * E) * Mφ / T' ^ 2 := by gcongr
      refine this.trans (le_of_eq ?_)
      ring
    · obtain ⟨z0, z1, z2⟩ := scaled_vanish hr
      simp only [gfLoc2, z0, z1, z2, zero_div, Complex.ofReal_zero, mul_zero, add_zero,
        norm_zero]
      split_ifs <;> first | exact le_rfl | positivity
  have ha := integral_norm_le_of_ite (by linarith) pt0
  have hb := integral_norm_le_of_ite (by linarith) pt2
  have hL := fourier_L1 (hc.of_le (by first | exact_mod_cast (le_top : (2 : ℕ∞) ≤ ⊤) | exact WithTop.coe_le_coe.2 le_top | norm_num)) hint hF hT0 ha hb
  refine hL.trans (le_of_eq ?_)
  field_simp
  ring
