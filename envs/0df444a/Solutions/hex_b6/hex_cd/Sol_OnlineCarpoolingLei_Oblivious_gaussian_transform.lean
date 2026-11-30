-- Prove2me | solution 1 for OnlineCarpoolingLei.Oblivious.gaussian_transform
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T13:49:49.190392+00:00
-- url     : https://prove2.me/submissions/ee48c873-8108-4873-a4ed-6c9b460c6b14

import Mathlib
import Definitions.hex_5a.hex_96.Def_OnlineCarpoolingLei_Oblivious_OneDimTransform
open MeasureTheory ProbabilityTheory Set
namespace A52
lemma pdf_le (x : ℝ) : gaussianPDFReal 0 100 x ≤ (√(2 * Real.pi * 100))⁻¹ := by
  rw [gaussianPDFReal]
  have h1 : Real.exp (-(x - 0) ^ 2 / (2 * ((100 : NNReal) : ℝ))) ≤ 1 := by
    apply Real.exp_le_one_iff.mpr
    have : (0:ℝ) ≤ (x - 0) ^ 2 / (2 * ((100 : NNReal) : ℝ)) := by positivity
    rw [neg_div]; linarith
  have h2 : (0:ℝ) ≤ (√(2 * Real.pi * ((100 : NNReal) : ℝ)))⁻¹ := by positivity
  calc (√(2 * Real.pi * ((100 : NNReal) : ℝ)))⁻¹ * Real.exp (-(x - 0) ^ 2 / (2 * ((100 : NNReal) : ℝ)))
      ≤ (√(2 * Real.pi * ((100 : NNReal) : ℝ)))⁻¹ * 1 := mul_le_mul_of_nonneg_left h1 h2
    _ = (√(2 * Real.pi * 100))⁻¹ := by norm_num
lemma window_prob (a : ℝ) : (gaussianReal 0 100).real (Icc (a - 4) (a + 4)) ≤ 1 / 3 := by
  have hv : (100 : NNReal) ≠ 0 := by norm_num
  have heq : (gaussianReal 0 100).real (Icc (a - 4) (a + 4)) =
      ∫ x in Icc (a - 4) (a + 4), gaussianPDFReal 0 100 x := by
    rw [measureReal_def, gaussianReal_apply_eq_integral 0 hv, ENNReal.toReal_ofReal]
    exact setIntegral_nonneg measurableSet_Icc (fun x _ => gaussianPDFReal_nonneg _ _ _)
  rw [heq]
  have hb := norm_setIntegral_le_of_norm_le_const (μ := volume) (s := Icc (a - 4) (a + 4))
    (f := gaussianPDFReal 0 100) (C := (√(2 * Real.pi * 100))⁻¹) (by simp)
    (fun x _ => by
      rw [Real.norm_of_nonneg (gaussianPDFReal_nonneg _ _ _)]; exact pdf_le x)
  have hvol : (volume : Measure ℝ).real (Icc (a - 4) (a + 4)) = 8 := by
    rw [Real.volume_real_Icc]; norm_num [max_eq_left]
  rw [hvol] at hb
  have hs : (24 : ℝ) ≤ √(2 * Real.pi * 100) := by
    rw [show (24:ℝ) = √(24^2) by rw [Real.sqrt_sq]; norm_num]
    apply Real.sqrt_le_sqrt
    nlinarith [Real.pi_gt_three]
  have hpos : (0:ℝ) < √(2 * Real.pi * 100) := by positivity
  have : (√(2 * Real.pi * 100))⁻¹ * 8 ≤ 1 / 3 := by
    rw [inv_mul_le_iff₀ hpos]; linarith
  exact (le_abs_self _).trans (hb.trans this)
lemma sq_integrable : Integrable (fun z : ℝ => z ^ 2) (gaussianReal 0 100) := by
  have := (memLp_id_gaussianReal (μ := 0) (v := 100) 2).integrable_sq
  simpa using this
lemma sq_integral : ∫ z, z ^ 2 ∂(gaussianReal 0 100) = 100 := by
  have h := variance_of_integral_eq_zero (μ := gaussianReal 0 100) (X := fun x : ℝ => x)
    measurable_id.aemeasurable (by simp)
  rw [variance_fun_id_gaussianReal] at h
  rw [← h]; norm_num
lemma slope_le {g : ℝ → ℝ} (hg : ConvexOn ℝ univ g) {a b c d : ℝ} (hab : a < b) (hcd : c < d)
    (hac : a ≤ c) (hbd : b ≤ d) : (g b - g a) / (b - a) ≤ (g d - g c) / (d - c) := by
  have h1 : (g b - g a) / (b - a) ≤ (g d - g a) / (d - a) :=
    hg.secant_mono (mem_univ a) (mem_univ b) (mem_univ d) hab.ne' (by linarith) hbd
  have h2 : (g a - g d) / (a - d) ≤ (g c - g d) / (c - d) :=
    hg.secant_mono (mem_univ d) (mem_univ a) (mem_univ c) (by linarith) hcd.ne hac
  have e1 : (g a - g d) / (a - d) = (g d - g a) / (d - a) := by
    rw [← neg_div_neg_eq]; ring_nf
  have e2 : (g c - g d) / (c - d) = (g d - g c) / (d - c) := by
    rw [← neg_div_neg_eq]; ring_nf
  linarith
lemma slope_le' {g : ℝ → ℝ} (hg : ConvexOn ℝ univ g) {a b c d : ℝ} (hab : a < b) (hcd : c < d)
    (hac : a ≤ c) (hbd : b ≤ d) : (g b - g a) * (d - c) ≤ (g d - g c) * (b - a) := by
  have h := slope_le hg hab hcd hac hbd
  rw [div_le_div_iff₀ (by linarith) (by linarith)] at h
  exact h
lemma seg_le {g : ℝ → ℝ} (hg : ConvexOn ℝ univ g) {a b s : ℝ} (has : a ≤ s) (hsb : s ≤ b) :
    g s ≤ max (g a) (g b) := by
  apply hg.le_on_segment (mem_univ a) (mem_univ b)
  rw [segment_eq_Icc (has.trans hsb)]; exact ⟨has, hsb⟩
lemma case1 {g : ℝ → ℝ} (hgc : ConvexOn ℝ univ g) (hcont : Continuous g) (ξ κ : ℝ)
    (hL : g (ξ - 2) = κ) (hR : g (ξ + 2) = κ) (Ψ : ℝ → ℝ)
    (hΨ : ∀ z s, z - 2 ≤ s → s ≤ z + 2 → Ψ z ≤ max κ (g s)) :
    ∃ h : ℝ → ℝ, Integrable h (gaussianReal 0 100) ∧ 0 ≤ ∫ z, h z ∂(gaussianReal 0 100) ∧
      ∀ z, h z ≤ g z - Ψ z := by
  obtain ⟨m, hm, hmin⟩ : ∃ m ∈ Ioo (ξ - 2) (ξ + 2), ∀ s ∈ Icc (ξ - 2) (ξ + 2), g m ≤ g s := by
    obtain ⟨m0, hm0, hmin0⟩ := (isCompact_Icc (a := ξ - 2) (b := ξ + 2)).exists_isMinOn
      (nonempty_Icc.2 (by linarith)) hcont.continuousOn
    by_cases hin : m0 ∈ Ioo (ξ - 2) (ξ + 2)
    · exact ⟨m0, hin, fun s hs => hmin0 hs⟩
    · refine ⟨ξ, ⟨by linarith, by linarith⟩, fun s hs => ?_⟩
      have hgm0 : g m0 = κ := by
        have : m0 = ξ - 2 ∨ m0 = ξ + 2 := by
          simp only [mem_Ioo, not_and_or, not_lt] at hin
          rcases hin with h | h
          · left; linarith [hm0.1]
          · right; linarith [hm0.2]
        rcases this with h | h <;> rw [h] <;> assumption
      have h1 : g ξ ≤ max (g (ξ - 2)) (g (ξ + 2)) := seg_le hgc (by linarith) (by linarith)
      have h2 : g m0 ≤ g s := hmin0 hs
      rw [hL, hR, max_self] at h1; linarith
  set H := κ - g m with hH
  have hH0 : 0 ≤ H := by
    have := hmin (ξ - 2) ⟨le_rfl, by linarith⟩; rw [hL] at this; linarith
  have hI : Integrable ((Icc (ξ - 4) (ξ + 4)).indicator (1 : ℝ → ℝ)) (gaussianReal 0 100) :=
    (integrable_const (1:ℝ)).indicator measurableSet_Icc
  refine ⟨fun z => H / 2 - (3 * H / 2) * (Icc (ξ - 4) (ξ + 4)).indicator 1 z, ?_, ?_, ?_⟩
  · exact (integrable_const _).sub (hI.const_mul _)
  · show 0 ≤ ∫ z, (H / 2 - (3 * H / 2) * (Icc (ξ - 4) (ξ + 4)).indicator 1 z) ∂(gaussianReal 0 100)
    rw [integral_sub (integrable_const _) (hI.const_mul _),
      integral_const, integral_const_mul, integral_indicator_one measurableSet_Icc]
    have hw := window_prob ξ
    simp only [probReal_univ, smul_eq_mul, one_mul]
    nlinarith
  · intro z
    have hw : 0 < m - (ξ - 2) := by linarith [hm.1]
    have hw4 : m - (ξ - 2) ≤ 4 := by linarith [hm.2]
    have hw' : 0 < ξ + 2 - m := by linarith [hm.2]
    have hw4' : ξ + 2 - m ≤ 4 := by linarith [hm.1]
    show H / 2 - (3 * H / 2) * (Icc (ξ - 4) (ξ + 4)).indicator 1 z ≤ g z - Ψ z
    by_cases hz : z ∈ Icc (ξ - 4) (ξ + 4)
    · rw [indicator_of_mem hz]
      simp only [Pi.one_apply, mul_one]
      have hzJ := hz
      rw [mem_Icc] at hzJ
      set s := max (ξ - 2) (min z (ξ + 2)) with hs
      have hs1 : ξ - 2 ≤ s := le_max_left _ _
      have hs2 : s ≤ ξ + 2 := max_le (by linarith) (min_le_right _ _)
      have hgs : g s ≤ κ := by
        have := seg_le hgc hs1 hs2; rw [hL, hR, max_self] at this; exact this
      have hzs1 : z - 2 ≤ s := by
        rcases le_total z (ξ + 2) with h | h
        · have : min z (ξ + 2) = z := min_eq_left h
          rw [hs, this]; exact le_max_of_le_right (by linarith)
        · have : min z (ξ + 2) = ξ + 2 := min_eq_right h
          rw [hs, this, max_eq_right (by linarith)]; linarith
      have hzs2 : s ≤ z + 2 := max_le (by linarith) (min_le_left _ _ |>.trans (by linarith))
      have hΨz : Ψ z ≤ κ := (hΨ z s hzs1 hzs2).trans (max_le le_rfl hgs)
      have hgz : κ - H ≤ g z := by
        rw [hH]; simp only [sub_sub_cancel]
        rcases lt_or_ge z (ξ - 2) with h1 | h1
        · have := slope_le' hgc h1 hm.1 h1.le hm.1.le
          rw [hL] at this
          have : g m - κ ≤ 0 := by linarith [hmin (ξ - 2) ⟨le_rfl, by linarith⟩]
          nlinarith [hmin (ξ - 2) ⟨le_rfl, by linarith⟩]
        rcases le_or_gt z (ξ + 2) with h2 | h2
        · exact hmin z ⟨h1, h2⟩
        · have := slope_le' hgc hm.2 (by linarith : ξ + 2 < z) hm.2.le (by linarith)
          rw [hR] at this
          nlinarith [hmin (ξ + 2) ⟨by linarith, le_rfl⟩]
      linarith
    · rw [indicator_of_notMem hz]
      simp only [mul_zero, sub_zero]
      rw [mem_Icc, not_and_or, not_le, not_le] at hz
      rcases hz with hz | hz
      · have hΨz := hΨ z (z + 2) (by linarith) le_rfl
        have e1 := slope_le' hgc (by linarith : z < ξ - 2) hm.1 (by linarith) hm.1.le
        have e2 := slope_le' hgc (by linarith : z < z + 2) hm.1 (by linarith) (by linarith [hm.1])
        rw [hL] at e1 e2
        have k1 : H / 2 ≤ g z - κ := by nlinarith
        have k2 : H / 2 ≤ g z - g (z + 2) := by nlinarith
        have : max κ (g (z + 2)) ≤ g z - H / 2 := max_le (by linarith) (by linarith)
        linarith
      · have hΨz := hΨ z (z - 2) le_rfl (by linarith)
        have e1 := slope_le' hgc hm.2 (by linarith : ξ + 2 < z) hm.2.le (by linarith)
        have e2 := slope_le' hgc hm.2 (by linarith : z - 2 < z) (by linarith [hm.2]) (by linarith)
        rw [hR] at e1 e2
        have k1 : H / 2 ≤ g z - κ := by nlinarith
        have k2 : H / 2 ≤ g z - g (z - 2) := by nlinarith
        have : max κ (g (z - 2)) ≤ g z - H / 2 := max_le (by linarith) (by linarith)
        linarith
lemma xi_eq {g : ℝ → ℝ} (hgc : ConvexOn ℝ univ g) (hcont : Continuous g) (ξ : ℝ)
    (hξ : ξ ∈ Icc (-27 : ℝ) 27)
    (hmin : ∀ η ∈ Icc (-27 : ℝ) 27, max (g (ξ - 2)) (g (ξ + 2)) ≤ max (g (η - 2)) (g (η + 2)))
    (hlt : g (ξ + 2) < g (ξ - 2)) : ξ = 27 := by
  by_contra hne
  have hξ' : ξ < 27 := lt_of_le_of_ne hξ.2 hne
  have hev : ∀ᶠ y in nhds (ξ + 2), g y < g (ξ - 2) :=
    (hcont.tendsto (ξ + 2)).eventually (gt_mem_nhds hlt)
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 hev
  set t := min (min (ε / 2) (27 - ξ)) 1 with ht
  have ht0 : 0 < t := lt_min (lt_min (by linarith) (by linarith)) one_pos
  have ht1 : t ≤ 27 - ξ := (min_le_left _ _).trans (min_le_right _ _)
  have ht2 : t ≤ ε / 2 := (min_le_left _ _).trans (min_le_left _ _)
  have ht3 : t ≤ 1 := min_le_right _ _
  have hR : g (ξ + t + 2) < g (ξ - 2) := by
    apply hball
    rw [Real.dist_eq, show ξ + t + 2 - (ξ + 2) = t by ring, abs_of_pos ht0]; linarith
  have hL : g (ξ + t - 2) < g (ξ - 2) := by
    have key := hgc.2 (mem_univ (ξ - 2)) (mem_univ (ξ + 2)) (by linarith : (0:ℝ) ≤ 1 - t / 4)
      (by linarith : (0:ℝ) ≤ t / 4) (by ring : 1 - t / 4 + t / 4 = 1)
    simp only [smul_eq_mul] at key
    have e : (1 - t / 4) * (ξ - 2) + t / 4 * (ξ + 2) = ξ + t - 2 := by ring
    rw [e] at key
    nlinarith
  have := hmin (ξ + t) ⟨by linarith [hξ.1], by linarith⟩
  have h1 : max (g (ξ + t - 2)) (g (ξ + t + 2)) < g (ξ - 2) := max_lt hL hR
  have h2 : g (ξ - 2) ≤ max (g (ξ - 2)) (g (ξ + 2)) := le_max_left _ _
  linarith
lemma case2 {g : ℝ → ℝ} (hgc : ConvexOn ℝ univ g) (hcont : Continuous g) (ξ : ℝ)
    (hξ : ξ ∈ Icc (-27 : ℝ) 27)
    (hmin : ∀ η ∈ Icc (-27 : ℝ) 27, max (g (ξ - 2)) (g (ξ + 2)) ≤ max (g (η - 2)) (g (η + 2)))
    (hlt : g (ξ + 2) < g (ξ - 2)) (Ψ : ℝ → ℝ)
    (hΨ : ∀ z s, z - 2 ≤ s → s ≤ z + 2 → Ψ z ≤ max (max (g (ξ - 2)) (g (ξ + 2))) (g s)) :
    ∃ h : ℝ → ℝ, Integrable h (gaussianReal 0 100) ∧ 0 ≤ ∫ z, h z ∂(gaussianReal 0 100) ∧
      ∀ z, h z ≤ g z - Ψ z := by
  have h27 := xi_eq hgc hcont ξ hξ hmin hlt
  subst h27
  have e1 : (27:ℝ) - 2 = 25 := by norm_num
  have e2 : (27:ℝ) + 2 = 29 := by norm_num
  rw [e1, e2] at hlt hΨ
  have hκ : max (g 25) (g 29) = g 25 := max_eq_left hlt.le
  rw [hκ] at hΨ
  set β := (g 23 - g 25) / 2 with hβ
  have hβ0 : 0 < β := by
    have := slope_le' hgc (by norm_num : (23:ℝ) < 25) (by norm_num : (25:ℝ) < 29) (by norm_num)
      (by norm_num)
    rw [hβ]; nlinarith
  set c : ℝ := 2 / 529 + 1 / 100 with hc
  refine ⟨fun z => 2 * β - (β * c) * z ^ 2, ?_, ?_, ?_⟩
  · exact (integrable_const _).sub (sq_integrable.const_mul _)
  · show 0 ≤ ∫ z, (2 * β - (β * c) * z ^ 2) ∂(gaussianReal 0 100)
    rw [integral_sub (integrable_const _) (sq_integrable.const_mul _), integral_const,
      integral_const_mul, sq_integral]
    simp only [probReal_univ, smul_eq_mul, one_mul]
    rw [hc]; nlinarith
  · intro z
    show 2 * β - (β * c) * z ^ 2 ≤ g z - Ψ z
    rcases lt_or_ge z 23 with h1 | h1
    · have hΨz := hΨ z (z + 2) (by linarith) le_rfl
      have e1 := slope_le' hgc (by linarith : z < 25) (by norm_num : (23:ℝ) < 25) h1.le le_rfl
      have e2 := slope_le' hgc (by linarith : z < z + 2) (by norm_num : (23:ℝ) < 25) h1.le
        (by linarith)
      have k1 : 2 * β ≤ g z - g 25 := by rw [hβ] at *; nlinarith
      have k2 : 2 * β ≤ g z - g (z + 2) := by rw [hβ] at *; nlinarith
      have : max (g 25) (g (z + 2)) ≤ g z - 2 * β := max_le (by linarith) (by linarith)
      have : 0 ≤ (β * c) * z ^ 2 := by positivity
      linarith
    rcases le_or_gt z 25 with h2 | h2
    · have hΨz := hΨ z 25 (by linarith) (by linarith)
      rw [max_self] at hΨz
      have hgz : g 25 ≤ g z := by
        rcases eq_or_lt_of_le h2 with h | h
        · rw [h]
        · have := slope_le' hgc h (by norm_num : (25:ℝ) < 29) h.le (by norm_num)
          nlinarith
      have hz2 : 529 ≤ z ^ 2 := by nlinarith
      have : 2 * β ≤ (β * c) * z ^ 2 := by
        rw [hc]; nlinarith
      linarith
    · have hΨz := hΨ z z (by linarith) (by linarith)
      have e1 := slope_le' hgc (by norm_num : (23:ℝ) < 25) h2 (by norm_num) h2.le
      have k1 : -β * (z - 25) ≤ g z - g 25 := by rw [hβ]; nlinarith
      have hmx : g z - max (g 25) (g z) ≥ -β * (z - 25) := by
        rcases le_total (g 25) (g z) with h | h
        · rw [max_eq_right h]; nlinarith
        · rw [max_eq_left h]; linarith
      have : 2 * β - (β * c) * z ^ 2 ≤ -β * (z - 25) := by
        have hs : 2 - (2 / 529 + 1 / 100) * z ^ 2 + (z - 25) ≤ 0 := by nlinarith [sq_nonneg (z - 50)]
        rw [hc]; nlinarith [mul_nonpos_of_nonneg_of_nonpos hβ0.le hs]
      linarith
lemma core {g : ℝ → ℝ} (hgc : ConvexOn ℝ univ g) (hcont : Continuous g) (ξ : ℝ)
    (hξ : ξ ∈ Icc (-27 : ℝ) 27)
    (hmin : ∀ η ∈ Icc (-27 : ℝ) 27, max (g (ξ - 2)) (g (ξ + 2)) ≤ max (g (η - 2)) (g (η + 2)))
    (hord : g (ξ + 2) ≤ g (ξ - 2)) (Ψ : ℝ → ℝ)
    (hΨ : ∀ z s, z - 2 ≤ s → s ≤ z + 2 → Ψ z ≤ max (max (g (ξ - 2)) (g (ξ + 2))) (g s)) :
    ∃ h : ℝ → ℝ, Integrable h (gaussianReal 0 100) ∧ 0 ≤ ∫ z, h z ∂(gaussianReal 0 100) ∧
      ∀ z, h z ≤ g z - Ψ z := by
  rcases eq_or_lt_of_le hord with heq | hlt
  · refine case1 hgc hcont ξ (g (ξ - 2)) rfl heq Ψ ?_
    intro z s h1 h2
    have := hΨ z s h1 h2
    rwa [heq, max_self] at this
  · exact case2 hgc hcont ξ hξ hmin hlt Ψ hΨ
lemma neg_pres : MeasurePreserving (MeasurableEquiv.neg ℝ) (gaussianReal 0 100) (gaussianReal 0 100) := by
  refine ⟨(MeasurableEquiv.neg ℝ).measurable, ?_⟩
  have := gaussianReal_map_neg (μ := 0) (v := 100)
  simp only [neg_zero] at this
  exact this
theorem main (g : ℝ → ℝ) (hg_nonneg : ∀ s, 0 ≤ g s)
    (hg_convex : ConvexOn ℝ Set.univ g) :
    ∫⁻ z, ENNReal.ofReal (OnlineCarpoolingLei.Oblivious.psi1 g z) ∂(gaussianReal 0 100) ≤
      ∫⁻ z, ENNReal.ofReal (g z) ∂(gaussianReal 0 100) := by
  open OnlineCarpoolingLei.Oblivious in
  have hcont : Continuous g := by
    have := hg_convex.continuousOn isOpen_univ
    exact continuousOn_univ.1 this
  set φ : ℝ → ℝ := fun η => max (g (η - 2)) (g (η + 2)) with hφ
  have hφc : Continuous φ := by
    rw [hφ]; fun_prop
  obtain ⟨ξ, hξ, hξmin⟩ := (isCompact_Icc (a := (-27 : ℝ)) (b := 27)).exists_isMinOn
    (nonempty_Icc.2 (by norm_num)) hφc.continuousOn
  have hmin : ∀ η ∈ Icc (-27 : ℝ) 27, max (g (ξ - 2)) (g (ξ + 2)) ≤ max (g (η - 2)) (g (η + 2)) :=
    fun η hη => hξmin hη
  have hkappa : OnlineCarpoolingLei.Oblivious.kappa g = max (g (ξ - 2)) (g (ξ + 2)) := by
    unfold OnlineCarpoolingLei.Oblivious.kappa
    apply IsLeast.csInf_eq
    refine ⟨⟨ξ, hξ, rfl⟩, ?_⟩
    rintro _ ⟨η, hη, rfl⟩
    exact hmin η hη
  have hslide : ∀ z s, z - 2 ≤ s → s ≤ z + 2 → OnlineCarpoolingLei.Oblivious.slideMin g z ≤ g s := by
    intro z s h1 h2
    unfold OnlineCarpoolingLei.Oblivious.slideMin
    apply csInf_le
    · refine ⟨0, ?_⟩
      rintro _ ⟨t, _, rfl⟩
      exact hg_nonneg t
    · exact ⟨s, ⟨h1, h2⟩, rfl⟩
  have hpsi : ∀ z s, z - 2 ≤ s → s ≤ z + 2 →
      OnlineCarpoolingLei.Oblivious.psi1 g z ≤ max (max (g (ξ - 2)) (g (ξ + 2))) (g s) := by
    intro z s h1 h2
    unfold OnlineCarpoolingLei.Oblivious.psi1
    rw [hkappa]
    exact max_le_max le_rfl (hslide z s h1 h2)
  have hpsi0 : ∀ z, 0 ≤ OnlineCarpoolingLei.Oblivious.psi1 g z := by
    intro z
    unfold OnlineCarpoolingLei.Oblivious.psi1
    rw [hkappa]
    exact le_max_of_le_left (le_max_of_le_left (hg_nonneg _))
  obtain ⟨h, hint, hpos, hle⟩ : ∃ h : ℝ → ℝ, Integrable h (gaussianReal 0 100) ∧
      0 ≤ ∫ z, h z ∂(gaussianReal 0 100) ∧
      ∀ z, h z ≤ g z - OnlineCarpoolingLei.Oblivious.psi1 g z := by
    by_cases hord : g (ξ + 2) ≤ g (ξ - 2)
    · exact core hg_convex hcont ξ hξ hmin hord _ hpsi
    · push Not at hord
      set g' : ℝ → ℝ := fun s => g (-s) with hg'
      have hgc' : ConvexOn ℝ univ g' := by
        refine ⟨convex_univ, ?_⟩
        intro x _ y _ a b ha hb hab
        have := hg_convex.2 (mem_univ (-x)) (mem_univ (-y)) ha hb hab
        simp only [hg', smul_eq_mul] at this ⊢
        convert this using 2; ring
      have hcont' : Continuous g' := hcont.comp continuous_neg
      have hξ' : -ξ ∈ Icc (-27 : ℝ) 27 := ⟨by linarith [hξ.2], by linarith [hξ.1]⟩
      have e1 : ∀ η : ℝ, g' (η - 2) = g (-η + 2) := fun η => by simp only [hg']; ring_nf
      have e2 : ∀ η : ℝ, g' (η + 2) = g (-η - 2) := fun η => by simp only [hg']; ring_nf
      have hmin' : ∀ η ∈ Icc (-27 : ℝ) 27,
          max (g' (-ξ - 2)) (g' (-ξ + 2)) ≤ max (g' (η - 2)) (g' (η + 2)) := by
        intro η hη
        rw [e1, e2, e1, e2, neg_neg, max_comm, max_comm (g (-η + 2))]
        exact hmin (-η) ⟨by linarith [hη.2], by linarith [hη.1]⟩
      have hord' : g' (-ξ + 2) ≤ g' (-ξ - 2) := by
        rw [e2, e1, neg_neg]; exact hord.le
      have hΨ' : ∀ z s, z - 2 ≤ s → s ≤ z + 2 →
          OnlineCarpoolingLei.Oblivious.psi1 g (-z) ≤
            max (max (g' (-ξ - 2)) (g' (-ξ + 2))) (g' s) := by
        intro z s h1 h2
        rw [e1, e2, neg_neg, max_comm (g (ξ + 2))]
        exact hpsi (-z) (-s) (by linarith) (by linarith)
      obtain ⟨h', hint', hpos', hle'⟩ := core hgc' hcont' (-ξ) hξ' hmin' hord' _ hΨ'
      refine ⟨fun z => h' (-z), ?_, ?_, ?_⟩
      · have := (neg_pres.integrable_comp_emb (MeasurableEquiv.neg ℝ).measurableEmbedding).2 hint'
        exact this
      · have := neg_pres.integral_comp' (g := h')
        simp only [MeasurableEquiv.neg_apply] at this
        rw [this]; exact hpos'
      · intro z
        have := hle' (-z)
        simp only [hg', neg_neg] at this
        exact this
  by_cases htop : ∫⁻ z, ENNReal.ofReal (g z) ∂(gaussianReal 0 100) = ⊤
  · rw [htop]; exact le_top
  have hgint : Integrable g (gaussianReal 0 100) := by
    refine ⟨hcont.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ hg_nonneg)]
    exact lt_top_iff_ne_top.2 htop
  have hdint : Integrable (fun z => g z - h z) (gaussianReal 0 100) := hgint.sub hint
  calc ∫⁻ z, ENNReal.ofReal (OnlineCarpoolingLei.Oblivious.psi1 g z) ∂(gaussianReal 0 100)
      ≤ ∫⁻ z, ENNReal.ofReal (g z - h z) ∂(gaussianReal 0 100) := by
        apply lintegral_mono
        intro z
        apply ENNReal.ofReal_le_ofReal
        linarith [hle z]
    _ = ENNReal.ofReal (∫ z, (g z - h z) ∂(gaussianReal 0 100)) := by
        rw [ofReal_integral_eq_lintegral_ofReal hdint]
        exact ae_of_all _ (fun z => by show 0 ≤ g z - h z; linarith [hle z, hpsi0 z])
    _ ≤ ENNReal.ofReal (∫ z, g z ∂(gaussianReal 0 100)) := by
        apply ENNReal.ofReal_le_ofReal
        rw [integral_sub hgint hint]; linarith
    _ = ∫⁻ z, ENNReal.ofReal (g z) ∂(gaussianReal 0 100) :=
        ofReal_integral_eq_lintegral_ofReal hgint (ae_of_all _ hg_nonneg)
end A52
open OnlineCarpoolingLei.Oblivious
theorem solution (g : ℝ → ℝ) (hg_nonneg : ∀ s, 0 ≤ g s)
    (hg_convex : ConvexOn ℝ Set.univ g) :
    ∫⁻ z, ENNReal.ofReal (psi1 g z) ∂(gaussianReal 0 100) ≤
      ∫⁻ z, ENNReal.ofReal (g z) ∂(gaussianReal 0 100) :=
  A52.main g hg_nonneg hg_convex
