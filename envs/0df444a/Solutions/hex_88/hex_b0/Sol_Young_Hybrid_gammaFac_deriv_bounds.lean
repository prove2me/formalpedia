-- Prove2me | solution 1 for Young.Hybrid.gammaFac_deriv_bounds
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-17T17:15:07.518602+00:00
-- url     : https://prove2.me/submissions/5069f2d4-e384-4308-808e-f9bb2129aaa4

/-
Copyright 2026 Rasmus Rahbek Østergaard and contributors. Licensed under the Apache License 2.0.
-/
import Definitions.hex_94.hex_be.Def_Young_Hybrid_GammaDeriv
import Definitions.hex_eb.hex_58.Def_Young_Hybrid_GammaFactor
import Definitions.hex_62.hex_ba.Def_Young_Hybrid_GammaRatio
import Theorems.hex_ab.hex_c1.Thm_Young_Hybrid_differentiableOn_digamma_rhp
import Theorems.hex_03.hex_da.Thm_Young_Hybrid_isOpen_rhp
import Theorems.hex_36.hex_f2.Thm_Young_Hybrid_ne_zero_of_re_pos
import Theorems.hex_b2.hex_14.Thm_Young_Hybrid_norm_deriv_digamma_sub_inv_le
import Theorems.hex_b5.hex_56.Thm_Young_Hybrid_norm_deriv_digamma_sub_le
import Theorems.hex_5b.hex_25.Thm_Young_Hybrid_norm_gammaFac_le
import Theorems.hex_27.hex_fa.Thm_Young_Hybrid_segment_bounds
import Mathlib

/-!
# Derivatives of the gamma factor `γ_s(r)` (Theorem 1.5, stage A1)

For `0 < σ₀ ≤ σ ≤ 1/2` and all real `y`, `r` (with `s = σ + iy`):
`|∂_r^j γ_s(r)| ≤ C (1 + |y|)^5 (1 + |r|)^{2σ - 1 - j}` for `j ≤ 2`.

The proof writes `γ' = γ L` with `L = (i/2)(ψ(a₊) - ψ(b₊) - ψ(a₋) + ψ(b₋))`, where
`a₊ = (s + ir)/2`, `b₊ = (1 - s + ir)/2`, `a₋ = (s - ir)/2`, `b₋ = (1 - s - ir)/2`.
Each pair `a, b` differs by `s - 1/2`, and the segment between them stays at distance
`≥ (σ₀/4)(1 + |r|)/(1 + |y|)` from `0`; so the mean value theorem with `|ψ'(z)| ≪ 1/|z|`
bounds `L`, and `ψ'(z) = 1/z + O(|z|^{-2})` bounds `L'`.
-/

open Filter Topology Set Metric

namespace Young.Hybrid





theorem digC_nonneg {δ : ℝ} (hδ : 0 < δ) : 0 ≤ digC δ := by unfold digC; positivity

theorem digK_nonneg {δ : ℝ} (hδ : 0 < δ) : 0 ≤ digK δ := by
  unfold digK; have := digC_nonneg hδ; positivity

theorem norm_deriv_digamma_le {δ : ℝ} (hδ : 0 < δ) {z : ℂ} (hz : δ ≤ z.re) :
    ‖deriv Complex.digamma z‖ ≤ digK δ / ‖z‖ := by
  have hz0 := ne_zero_of_re_pos (hδ.trans_le hz)
  have hR : 0 < ‖z‖ := norm_pos_iff.mpr hz0
  have hRδ : δ ≤ ‖z‖ := hz.trans (Complex.re_le_norm z)
  have h := norm_deriv_digamma_sub_inv_le hδ hz
  rw [← digC] at h
  have hC0 := digC_nonneg hδ
  have e : deriv Complex.digamma z = (deriv Complex.digamma z - 1 / z) + 1 / z := by ring
  rw [e]
  refine (norm_add_le _ _).trans ?_
  rw [norm_div, norm_one]
  have h2 : digC δ / ‖z‖ ^ 2 ≤ digC δ / δ / ‖z‖ := by
    rw [div_div, pow_two]
    exact div_le_div_of_nonneg_left hC0 (by positivity) (by nlinarith)
  have h3 : digK δ / ‖z‖ = digC δ / δ / ‖z‖ + 1 / ‖z‖ := by unfold digK; ring
  linarith

/-- Mean value bound for `ψ` along a segment. -/
theorem norm_digamma_sub_le {δ m : ℝ} (hδ : 0 < δ) (hm0 : 0 < m) {a b : ℂ}
    (hre : ∀ z ∈ segment ℝ a b, δ ≤ z.re) (hm : ∀ z ∈ segment ℝ a b, m ≤ ‖z‖) :
    ‖Complex.digamma b - Complex.digamma a‖ ≤ digK δ / m * ‖b - a‖ := by
  refine Convex.norm_image_sub_le_of_norm_deriv_le (fun z hz ↦ ?_) (fun z hz ↦ ?_)
    (convex_segment a b) (left_mem_segment ℝ a b) (right_mem_segment ℝ a b)
  · exact differentiableOn_digamma_rhp.differentiableAt
      (isOpen_rhp.mem_nhds (hδ.trans_le (hre z hz)))
  · refine (norm_deriv_digamma_le hδ (hre z hz)).trans ?_
    exact div_le_div_of_nonneg_left (digK_nonneg hδ) hm0 (hm z hz)



/-! ### Distance from `0` along the segments -/



theorem segRad_pos {σ₀ : ℝ} (hσ₀ : 0 < σ₀) (y r : ℝ) : 0 < segRad σ₀ y r := by
  unfold segRad; positivity

theorem segRad_le {σ₀ y r : ℝ} (hσ₀ : 0 < σ₀) (hσ₀2 : σ₀ ≤ 1 / 2) {z : ℂ}
    (hre : σ₀ / 2 ≤ z.re) (him : (|r| - |y|) / 2 ≤ |z.im|) : segRad σ₀ y r ≤ ‖z‖ := by
  unfold segRad
  have hy := abs_nonneg y
  have hr := abs_nonneg r
  have h1 : z.re ≤ ‖z‖ := Complex.re_le_norm z
  have h2 : |z.im| ≤ ‖z‖ := Complex.abs_im_le_norm z
  rw [div_le_iff₀ (by positivity)]
  rcases le_or_gt |r| (2 * |y| + 1) with h | h
  · nlinarith
  · have : (1 + |r|) / 8 ≤ ‖z‖ := by linarith
    nlinarith





/-! ### Derivatives -/























/-! ### Bounds for `L` and `L'` -/

theorem pair_bounds {σ₀ y r u : ℝ} (hσ₀ : 0 < σ₀) (hσ₀2 : σ₀ ≤ 1 / 2) {a b : ℂ}
    (ha : σ₀ / 2 ≤ a.re) (hb : σ₀ / 2 ≤ b.re) (hai : a.im = u + y / 2) (hbi : b.im = u - y / 2)
    (hu : |u| = |r| / 2) (hba : ‖b - a‖ ≤ 1 + |y|) :
    ‖Complex.digamma b - Complex.digamma a‖ ≤ digK (σ₀ / 2) / segRad σ₀ y r * (1 + |y|) ∧
    ‖deriv Complex.digamma b - deriv Complex.digamma a‖ ≤
      (1 + |y| + 2 * digC (σ₀ / 2)) / segRad σ₀ y r ^ 2 := by
  have hm0 := segRad_pos hσ₀ y r
  have hδ : 0 < σ₀ / 2 := by positivity
  have hv : |y / 2| = |y| / 2 := by rw [abs_div, abs_two]
  have hseg : ∀ z ∈ segment ℝ a b, σ₀ / 2 ≤ z.re ∧ segRad σ₀ y r ≤ ‖z‖ := by
    intro z hz
    obtain ⟨h1, h2⟩ := segment_bounds ha hb hai hbi hz
    refine ⟨h1, segRad_le hσ₀ hσ₀2 h1 ?_⟩
    rw [hu, hv] at h2; linarith
  have hK := digK_nonneg hδ
  constructor
  · refine (norm_digamma_sub_le hδ hm0 (fun z hz ↦ (hseg z hz).1)
      (fun z hz ↦ (hseg z hz).2)).trans ?_
    exact mul_le_mul_of_nonneg_left hba (by positivity)
  · refine (norm_deriv_digamma_sub_le hδ hm0 ha hb (hseg a (left_mem_segment ℝ a b)).2
      (hseg b (right_mem_segment ℝ a b)).2).trans ?_
    gcongr

theorem gf_pts (σ y r : ℝ) :
    let s : ℂ := σ + y * Complex.I
    ((s + r * Complex.I) / 2).re = σ / 2 ∧ ((s + r * Complex.I) / 2).im = r / 2 + y / 2 ∧
    ((1 - s + r * Complex.I) / 2).re = (1 - σ) / 2 ∧
      ((1 - s + r * Complex.I) / 2).im = r / 2 - y / 2 ∧
    ((s - r * Complex.I) / 2).re = σ / 2 ∧ ((s - r * Complex.I) / 2).im = -(r / 2) + y / 2 ∧
    ((1 - s - r * Complex.I) / 2).re = (1 - σ) / 2 ∧
      ((1 - s - r * Complex.I) / 2).im = -(r / 2) - y / 2 := by
  intro s
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [s] <;> ring

theorem gf_diff_le {σ y : ℝ} (h0 : 0 ≤ σ) (h1 : σ ≤ 1) (r : ℝ) :
    ‖(1 - ((σ : ℂ) + y * Complex.I) + r * Complex.I) / 2 -
        ((σ : ℂ) + y * Complex.I + r * Complex.I) / 2‖ ≤ 1 + |y| ∧
    ‖(1 - ((σ : ℂ) + y * Complex.I) - r * Complex.I) / 2 -
        ((σ : ℂ) + y * Complex.I - r * Complex.I) / 2‖ ≤ 1 + |y| := by
  have key : ‖((1 / 2 - σ : ℝ) : ℂ) + ((-y : ℝ) : ℂ) * Complex.I‖ ≤ 1 + |y| := by
    refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, Complex.add_im, Complex.mul_im]
    simp only [mul_zero, zero_mul, sub_zero, add_zero, mul_one, zero_add, abs_neg]
    have : |1 / 2 - σ| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
    linarith
  constructor <;> convert key using 2 <;> push_cast <;> ring

theorem norm_gfL_le {σ₀ σ y : ℝ} (hσ₀ : 0 < σ₀) (hσ₀2 : σ₀ ≤ 1 / 2) (h1 : σ₀ ≤ σ)
    (h2 : σ ≤ 1 / 2) (r : ℝ) :
    ‖gfL (σ + y * Complex.I) r‖ ≤ digK (σ₀ / 2) / segRad σ₀ y r * (1 + |y|) ∧
    ‖gfL' (σ + y * Complex.I) r‖ ≤ (1 + |y| + 2 * digC (σ₀ / 2)) / (2 * segRad σ₀ y r ^ 2) := by
  obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8⟩ := gf_pts σ y r
  obtain ⟨d1, d2⟩ := gf_diff_le (σ := σ) (y := y) (by linarith) (by linarith) r
  have hu1 : |r / 2| = |r| / 2 := by rw [abs_div, abs_two]
  have hu2 : |-(r / 2)| = |r| / 2 := by rw [abs_neg, hu1]
  obtain ⟨P1, Q1⟩ := pair_bounds hσ₀ hσ₀2 (by rw [e1]; linarith) (by rw [e3]; linarith) e2 e4
    hu1 d1
  obtain ⟨P2, Q2⟩ := pair_bounds hσ₀ hσ₀2 (by rw [e5]; linarith) (by rw [e7]; linarith) e6 e8
    hu2 d2
  have hm0 := segRad_pos hσ₀ y r
  constructor
  · unfold gfL
    rw [norm_mul, norm_div, Complex.norm_I, Complex.norm_two]
    have := norm_sub_le
      (Complex.digamma (((σ : ℂ) + y * Complex.I + r * Complex.I) / 2) -
        Complex.digamma ((1 - ((σ : ℂ) + y * Complex.I) + r * Complex.I) / 2))
      (Complex.digamma (((σ : ℂ) + y * Complex.I - r * Complex.I) / 2) -
        Complex.digamma ((1 - ((σ : ℂ) + y * Complex.I) - r * Complex.I) / 2))
    rw [norm_sub_rev (Complex.digamma (((σ : ℂ) + y * Complex.I + r * Complex.I) / 2)),
      norm_sub_rev (Complex.digamma (((σ : ℂ) + y * Complex.I - r * Complex.I) / 2))] at this
    linarith
  · unfold gfL'
    rw [norm_mul, norm_neg, norm_div, norm_one, Complex.norm_ofNat]
    have := norm_add_le
      (deriv Complex.digamma (((σ : ℂ) + y * Complex.I + r * Complex.I) / 2) -
        deriv Complex.digamma ((1 - ((σ : ℂ) + y * Complex.I) + r * Complex.I) / 2))
      (deriv Complex.digamma (((σ : ℂ) + y * Complex.I - r * Complex.I) / 2) -
        deriv Complex.digamma ((1 - ((σ : ℂ) + y * Complex.I) - r * Complex.I) / 2))
    rw [norm_sub_rev (deriv Complex.digamma (((σ : ℂ) + y * Complex.I + r * Complex.I) / 2)),
      norm_sub_rev (deriv Complex.digamma (((σ : ℂ) + y * Complex.I - r * Complex.I) / 2))]
      at this
    have e : (1 + |y| + 2 * digC (σ₀ / 2)) / (2 * segRad σ₀ y r ^ 2) =
        1 / 4 * ((1 + |y| + 2 * digC (σ₀ / 2)) / segRad σ₀ y r ^ 2 +
          (1 + |y| + 2 * digC (σ₀ / 2)) / segRad σ₀ y r ^ 2) := by
      field_simp; ring
    rw [e]
    gcongr
    linarith

/-! ### The derivative bounds -/

theorem gf_alg {P Q G g l l' C0 A B : ℝ} (hP : 1 ≤ P) (hQ : 1 ≤ Q) (hG : 0 ≤ G) (hC0 : 0 ≤ C0)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hg0 : 0 ≤ g) (hl0 : 0 ≤ l) (hl'0 : 0 ≤ l')
    (hg : g ≤ C0 * P * G) (hl : l ≤ A * P ^ 2 / Q) (hl' : l' ≤ B * P ^ 3 / Q ^ 2) :
    g ≤ C0 * (1 + A + A ^ 2 + B) * P ^ 5 * G ∧
    g * l ≤ C0 * (1 + A + A ^ 2 + B) * P ^ 5 * G / Q ∧
    g * (l ^ 2 + l') ≤ C0 * (1 + A + A ^ 2 + B) * P ^ 5 * G / Q ^ 2 := by
  have hQ0 : 0 < Q := by linarith
  have hP0 : 0 ≤ P := by linarith
  have p1 : P ≤ P ^ 5 := le_self_pow₀ hP (by norm_num)
  have p3 : P ^ 3 ≤ P ^ 5 := pow_le_pow_right₀ hP (by norm_num)
  have p4 : P ^ 4 ≤ P ^ 5 := pow_le_pow_right₀ hP (by norm_num)
  have hD : 1 ≤ 1 + A + A ^ 2 + B := by nlinarith
  refine ⟨?_, ?_, ?_⟩
  · calc g ≤ C0 * P * G := hg
      _ ≤ C0 * (1 + A + A ^ 2 + B) * P ^ 5 * G := by
        have : C0 * P ≤ C0 * (1 + A + A ^ 2 + B) * P ^ 5 := by
          calc C0 * P = C0 * 1 * P := by ring
            _ ≤ C0 * (1 + A + A ^ 2 + B) * P ^ 5 := by gcongr
        exact mul_le_mul_of_nonneg_right this hG
  · calc g * l ≤ (C0 * P * G) * (A * P ^ 2 / Q) := mul_le_mul hg hl hl0 (by positivity)
      _ = C0 * A * P ^ 3 * G / Q := by ring
      _ ≤ C0 * (1 + A + A ^ 2 + B) * P ^ 5 * G / Q := by
        gcongr
        · linarith [sq_nonneg A]
  · have hl2 : l ^ 2 ≤ A ^ 2 * P ^ 4 / Q ^ 2 := by
      calc l ^ 2 ≤ (A * P ^ 2 / Q) ^ 2 := pow_le_pow_left₀ hl0 hl 2
        _ = A ^ 2 * P ^ 4 / Q ^ 2 := by ring
    have hsum : l ^ 2 + l' ≤ (A ^ 2 + B) * P ^ 4 / Q ^ 2 := by
      have : B * P ^ 3 / Q ^ 2 ≤ B * P ^ 4 / Q ^ 2 :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
          (pow_le_pow_right₀ hP (by norm_num)) hB) (by positivity)
      have e : (A ^ 2 + B) * P ^ 4 / Q ^ 2 = A ^ 2 * P ^ 4 / Q ^ 2 + B * P ^ 4 / Q ^ 2 := by ring
      linarith
    calc g * (l ^ 2 + l') ≤ (C0 * P * G) * ((A ^ 2 + B) * P ^ 4 / Q ^ 2) :=
          mul_le_mul hg hsum (by positivity) (by positivity)
      _ = C0 * (A ^ 2 + B) * (P * P ^ 4) * G / Q ^ 2 := by ring
      _ ≤ C0 * (1 + A + A ^ 2 + B) * P ^ 5 * G / Q ^ 2 := by
        rw [← pow_succ']
        gcongr
        linarith



end Young.Hybrid



open Filter Topology Set Metric
open Young
open Young.Hybrid

/-- **Derivative bounds for the gamma factor** (Young (4.8), with polynomial dependence on `y`):
for `0 < σ₀ ≤ σ ≤ 1/2` and all real `y`, `r`, with `s = σ + iy`,
`|γ_s(r)|`, `|γ_s'(r)|(1 + |r|)` and `|γ_s''(r)|(1 + |r|)²` are `≤ C (1 + |y|)^5 (1 + |r|)^{2σ-1}`.
Here `γ_s' = γ_s L` and `γ_s'' = γ_s (L² + L')` (`hasDerivAt_gammaFac`,
`hasDerivAt_gammaFac_mul_gfL`). -/
theorem solution {σ₀ : ℝ} (hσ₀ : 0 < σ₀) (hσ₀2 : σ₀ ≤ 1 / 2) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ σ y r : ℝ, σ₀ ≤ σ → σ ≤ 1 / 2 →
      ‖gammaFac (σ + y * Complex.I) r‖ ≤ C * (1 + |y|) ^ 5 * (1 + |r|) ^ (2 * σ - 1) ∧
      ‖gammaFac (σ + y * Complex.I) r * gfL (σ + y * Complex.I) r‖ ≤
        C * (1 + |y|) ^ 5 * (1 + |r|) ^ (2 * σ - 1) / (1 + |r|) ∧
      ‖gammaFac (σ + y * Complex.I) r *
          (gfL (σ + y * Complex.I) r ^ 2 + gfL' (σ + y * Complex.I) r)‖ ≤
        C * (1 + |y|) ^ 5 * (1 + |r|) ^ (2 * σ - 1) / (1 + |r|) ^ 2 := by
  obtain ⟨C0, hC0, hγ⟩ := norm_gammaFac_le hσ₀ hσ₀2
  set K := digK (σ₀ / 2)
  set Cd := digC (σ₀ / 2)
  have hK : 0 ≤ K := digK_nonneg (by positivity)
  have hCd : 0 ≤ Cd := digC_nonneg (by positivity)
  set A := 4 * K / σ₀
  set B := 8 * (1 + 2 * Cd) / σ₀ ^ 2
  refine ⟨C0 * (1 + A + A ^ 2 + B), by positivity, fun σ y r h1 h2 ↦ ?_⟩
  obtain ⟨hL, hL'⟩ := norm_gfL_le hσ₀ hσ₀2 h1 h2 (y := y) r
  have hP : 1 ≤ 1 + |y| := by linarith [abs_nonneg y]
  have hQ : 1 ≤ 1 + |r| := by linarith [abs_nonneg r]
  have hm : segRad σ₀ y r = σ₀ * (1 + |r|) / (4 * (1 + |y|)) := rfl
  have hL2 : ‖gfL (σ + y * Complex.I) r‖ ≤ A * (1 + |y|) ^ 2 / (1 + |r|) := by
    refine hL.trans (le_of_eq ?_)
    rw [hm]; simp only [A, K]; field_simp
  have hL'2 : ‖gfL' (σ + y * Complex.I) r‖ ≤ B * (1 + |y|) ^ 3 / (1 + |r|) ^ 2 := by
    refine hL'.trans ?_
    rw [hm]
    have e : (1 + |y| + 2 * Cd) / (2 * (σ₀ * (1 + |r|) / (4 * (1 + |y|))) ^ 2) =
        8 * (1 + |y| + 2 * Cd) * (1 + |y|) ^ 2 / σ₀ ^ 2 / (1 + |r|) ^ 2 := by
      field_simp; ring
    rw [e]
    have e2 : B * (1 + |y|) ^ 3 / (1 + |r|) ^ 2 =
        8 * ((1 + 2 * Cd) * (1 + |y|)) * (1 + |y|) ^ 2 / σ₀ ^ 2 / (1 + |r|) ^ 2 := by ring
    rw [e2]
    gcongr
    nlinarith
  have := gf_alg hP hQ (by positivity) hC0 (by positivity) (by positivity) (norm_nonneg _)
    (norm_nonneg _) (norm_nonneg _) (hγ σ y r h1 h2) hL2 hL'2
  obtain ⟨c1, c2, c3⟩ := this
  refine ⟨c1, ?_, ?_⟩
  · rw [norm_mul]; exact c2
  · rw [norm_mul]
    refine le_trans ?_ c3
    gcongr
    refine (norm_add_le _ _).trans ?_
    rw [norm_pow]
