-- Prove2me | solution 1 for MixScale.lemma_A_4
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-02T02:08:37.576146+00:00
-- url     : https://prove2.me/submissions/23cc8d78-b62f-4064-82e5-9ecd0e2c1aef

import Mathlib
import Definitions.hex_76.hex_69.Def_MixScale_Scalar

section
open MeasureTheory intervalIntegral

namespace MixScale.Dev.A4

lemma g_hasDeriv (g : ℝ → ℂ) (hg : ContDiffOn ℝ 1 g (Set.Icc 1 2)) (x : ℝ) (hx : x ∈ Set.Ioo (1:ℝ) 2) :
    HasDerivAt g (derivWithin g (Set.Icc 1 2) x) x := by
  have hd : DifferentiableWithinAt ℝ g (Set.Icc 1 2) x :=
    (hg.differentiableOn (by norm_num)) x (Set.Ioo_subset_Icc_self hx)
  have hmem : Set.Icc (1:ℝ) 2 ∈ nhds x := Icc_mem_nhds hx.1 hx.2
  have hda : DifferentiableAt ℝ g x := hd.differentiableAt hmem
  have : derivWithin g (Set.Icc 1 2) x = deriv g x := derivWithin_of_mem_nhds hmem
  rw [this]; exact hda.hasDerivAt

lemma part2 (g : ℝ → ℂ) (hg : ContDiffOn ℝ 1 g (Set.Icc 1 2)) (ω : ℝ) (hω : ω ≠ 0) :
    ‖∫ x in (1 : ℝ)..2, g x * Complex.exp ((ω * x : ℝ) * Complex.I)‖ ≤
        (‖g 1‖ + ‖g 2‖ + ∫ x in (1 : ℝ)..2, ‖derivWithin g (Set.Icc 1 2) x‖) / |ω| := by
  set g' := fun x => derivWithin g (Set.Icc 1 2) x with hg'
  set c : ℂ := (ω : ℂ) * Complex.I with hc
  have hc0 : c ≠ 0 := mul_ne_zero (by exact_mod_cast hω) Complex.I_ne_zero
  have hcn : ‖c‖ = |ω| := by simp [hc]
  set e : ℝ → ℂ := fun x => Complex.exp (c * (x : ℂ)) with he
  have he' : ∀ x : ℝ, Complex.exp ((ω * x : ℝ) * Complex.I) = e x := by
    intro x; simp only [he]; congr 1; simp only [hc]; push_cast; ring
  simp_rw [he']
  have hen : ∀ x, ‖e x‖ = 1 := by
    intro x; simp only [he, hc]
    have : (ω : ℂ) * Complex.I * (x : ℂ) = ((ω * x : ℝ) : ℂ) * Complex.I := by push_cast; ring
    rw [this, Complex.norm_exp_ofReal_mul_I]
  have hed : ∀ x : ℝ, HasDerivAt e (c * e x) x := by
    intro x
    have h1 : HasDerivAt (fun x : ℝ => c * (x : ℂ)) c x := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := x)).const_mul c
    simpa [he, mul_comm] using h1.cexp
  have hecont : Continuous e := continuous_iff_continuousAt.2 fun x => (hed x).continuousAt
  have hgc : ContinuousOn g (Set.Icc 1 2) := hg.continuousOn
  have hg'c : ContinuousOn g' (Set.Icc 1 2) :=
    hg.continuousOn_derivWithin (uniqueDiffOn_Icc (by norm_num)) le_rfl
  set F : ℝ → ℂ := fun x => g x * e x / c with hF
  set F' : ℝ → ℂ := fun x => g' x * e x / c + g x * e x with hF'
  have hFc : ContinuousOn F (Set.Icc 1 2) :=
    ((hgc.mul hecont.continuousOn).div_const c)
  have hFd : ∀ x ∈ Set.Ioo (1:ℝ) 2, HasDerivWithinAt F (F' x) (Set.Ioi x) x := by
    intro x hx
    have h := ((g_hasDeriv g hg x hx).mul (hed x)).div_const c
    have : (g' x * e x + g x * (c * e x)) / c = F' x := by
      simp only [hF']; field_simp
    rw [this] at h
    exact h.hasDerivWithinAt
  have hF'i : IntervalIntegrable F' volume 1 2 := by
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le (by norm_num)]
    exact ((hg'c.mul hecont.continuousOn).div_const c).add (hgc.mul hecont.continuousOn)
  have hftc := integral_eq_sub_of_hasDeriv_right_of_le (by norm_num) hFc hFd hF'i
  have i1 : IntervalIntegrable (fun x => g' x * e x / c) volume 1 2 := by
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le (by norm_num)]
    exact (hg'c.mul hecont.continuousOn).div_const c
  have i2 : IntervalIntegrable (fun x => g x * e x) volume 1 2 := by
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le (by norm_num)]
    exact hgc.mul hecont.continuousOn
  have hsplit : ∫ x in (1:ℝ)..2, F' x = (∫ x in (1:ℝ)..2, g' x * e x / c) +
      ∫ x in (1:ℝ)..2, g x * e x := integral_add i1 i2
  have hdiv : ∫ x in (1:ℝ)..2, g' x * e x / c = (∫ x in (1:ℝ)..2, g' x * e x) / c :=
    intervalIntegral.integral_div c _
  have hmain : ∫ x in (1:ℝ)..2, g x * e x = F 2 - F 1 - (∫ x in (1:ℝ)..2, g' x * e x) / c := by
    rw [hsplit, hdiv] at hftc
    linear_combination hftc
  rw [hmain]
  have hI : ‖∫ x in (1:ℝ)..2, g' x * e x‖ ≤ ∫ x in (1:ℝ)..2, ‖g' x‖ := by
    refine (intervalIntegral.norm_integral_le_integral_norm (by norm_num)).trans ?_
    apply le_of_eq; apply integral_congr; intro x _; simp [norm_mul, hen]
  have hpos : 0 < |ω| := abs_pos.2 hω
  calc ‖F 2 - F 1 - (∫ x in (1:ℝ)..2, g' x * e x) / c‖
      ≤ ‖F 2‖ + ‖F 1‖ + ‖(∫ x in (1:ℝ)..2, g' x * e x) / c‖ := by
        refine (norm_sub_le _ _).trans ?_
        gcongr; exact norm_sub_le _ _
    _ ≤ ‖g 2‖ / |ω| + ‖g 1‖ / |ω| + (∫ x in (1:ℝ)..2, ‖g' x‖) / |ω| := by
        have a1 : ‖F 2‖ = ‖g 2‖ / |ω| := by simp [hF, norm_div, hen, hcn]
        have a2 : ‖F 1‖ = ‖g 1‖ / |ω| := by simp [hF, norm_div, hen, hcn]
        rw [a1, a2, norm_div, hcn]
        gcongr
    _ = _ := by ring


lemma part1 (g : ℝ → ℂ) (hg : ContDiffOn ℝ 1 g (Set.Icc 1 2)) (n : ℕ) (G : ℝ) (hn : 0 < n)
    (hG : ∀ x ∈ Set.Icc (1 : ℝ) 2, ‖derivWithin g (Set.Icc 1 2) x‖ ≤ G) :
    ‖((n : ℂ)⁻¹ * ∑ l ∈ Finset.range n, g (gridPt n l)) - ∫ x in (1 : ℝ)..2, g x‖ ≤
        G / (2 * (n : ℝ)) := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  set a : ℕ → ℝ := fun l => 1 + (l : ℝ) / n with ha
  have hgc : ContinuousOn g (Set.Icc 1 2) := hg.continuousOn
  have hcell : ∀ l < n, a (l + 1) ≤ 2 ∧ 1 ≤ a l ∧ a l ≤ a (l + 1) := by
    intro l hl
    have h1 : ((l : ℝ) + 1) ≤ n := by exact_mod_cast hl
    have h2 : ((l : ℝ) + 1) / n ≤ 1 := by rw [div_le_one hnR]; exact h1
    have h3 : 0 ≤ (l : ℝ) / n := by positivity
    simp only [ha]; push_cast
    refine ⟨by linarith, by linarith, ?_⟩
    have : (l : ℝ) / n ≤ ((l : ℝ) + 1) / n := by gcongr; linarith
    linarith
  have hint : ∀ l < n, IntervalIntegrable g volume (a l) (a (l + 1)) := by
    intro l hl
    obtain ⟨h1, h2, h3⟩ := hcell l hl
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le h3]
    exact hgc.mono (Set.Icc_subset_Icc h2 h1)
  have hsum := intervalIntegral.sum_integral_adjacent_intervals (f := g) (μ := volume) hint
  have ha0 : a 0 = 1 := by simp [ha]
  have han : a n = 2 := by simp only [ha]; field_simp; norm_num
  rw [ha0, han] at hsum
  rw [← hsum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  have key : ∀ l ∈ Finset.range n, ‖(n : ℂ)⁻¹ * g (gridPt n l) - ∫ x in a l..a (l + 1), g x‖ ≤
      G * (1 / (n : ℝ)) ^ 2 / 2 := by
    intro l hl
    have hl' : l < n := Finset.mem_range.1 hl
    obtain ⟨h1, h2, h3⟩ := hcell l hl'
    have hconst : (n : ℂ)⁻¹ * g (gridPt n l) = ∫ x in a l..a (l + 1), g (gridPt n l) := by
      rw [intervalIntegral.integral_const]
      have : a (l + 1) - a l = 1 / (n : ℝ) := by simp only [ha]; push_cast; ring
      rw [this, Complex.real_smul]; push_cast; simp
    have hxl : gridPt n l = a l + (1 / (n : ℝ)) / 2 := by simp only [gridPt, ha]; ring
    have hxlm : gridPt n l ∈ Set.Icc (1 : ℝ) 2 := by
      have : a l + (1 / (n : ℝ)) / 2 ≤ a (l + 1) := by
        have : a (l + 1) = a l + 1 / (n : ℝ) := by simp only [ha]; push_cast; ring
        rw [this]; have : 0 < 1 / (n : ℝ) := by positivity
        linarith
      rw [hxl]; constructor <;> linarith [show 0 < 1 / (n : ℝ) by positivity]
    rw [hconst, ← intervalIntegral.integral_sub (by simp) (hint l hl')]
    have hb := intervalIntegral.norm_integral_le_of_norm_le_const (a := a l) (b := a (l + 1))
      (f := fun x => g (gridPt n l) - g x) (C := G * (1 / (n : ℝ)) / 2) (by
        intro x hx
        rw [Set.uIoc_of_le h3] at hx
        have hxI : x ∈ Set.Icc (1 : ℝ) 2 := ⟨by linarith [hx.1], by linarith [hx.2]⟩
        have hmv := Convex.norm_image_sub_le_of_norm_derivWithin_le
          (hg.differentiableOn (by norm_num)) hG (convex_Icc 1 2) hxI hxlm
        have hd : ‖x - gridPt n l‖ ≤ (1 / (n : ℝ)) / 2 := by
          have : a (l + 1) = a l + 1 / (n : ℝ) := by simp only [ha]; push_cast; ring
          rw [Real.norm_eq_abs, abs_le]; constructor <;> nlinarith [hx.1, hx.2]
        have hG0 : 0 ≤ G := le_trans (norm_nonneg _) (hG 1 ⟨le_rfl, by norm_num⟩)
        calc _ ≤ G * ‖gridPt n l - x‖ := hmv
          _ ≤ G * ((1 / (n : ℝ)) / 2) := by rw [norm_sub_rev]; gcongr
          _ = _ := by ring)
    have hw : |a (l + 1) - a l| = 1 / (n : ℝ) := by
      rw [abs_of_nonneg (by linarith)]; simp only [ha]; push_cast; ring
    rw [hw] at hb
    calc _ ≤ _ := hb
      _ = _ := by ring
  calc _ ≤ ∑ l ∈ Finset.range n, ‖(n : ℂ)⁻¹ * g (gridPt n l) - ∫ x in a l..a (l + 1), g x‖ :=
        norm_sum_le _ _
    _ ≤ ∑ l ∈ Finset.range n, G * (1 / (n : ℝ)) ^ 2 / 2 := Finset.sum_le_sum key
    _ = _ := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        field_simp

end MixScale.Dev.A4

namespace MixScale
open Dev.A4

theorem chk_lemma_A_4 (g : ℝ → ℂ) (hg : ContDiffOn ℝ 1 g (Set.Icc 1 2)) :
    (∀ (n : ℕ) (G : ℝ), 0 < n → (∀ x ∈ Set.Icc (1 : ℝ) 2, ‖derivWithin g (Set.Icc 1 2) x‖ ≤ G) →
      ‖((n : ℂ)⁻¹ * ∑ l ∈ Finset.range n, g (gridPt n l)) - ∫ x in (1 : ℝ)..2, g x‖ ≤
        G / (2 * (n : ℝ))) ∧
    ∀ ω : ℝ, ω ≠ 0 →
      ‖∫ x in (1 : ℝ)..2, g x * Complex.exp ((ω * x : ℝ) * Complex.I)‖ ≤
        (‖g 1‖ + ‖g 2‖ + ∫ x in (1 : ℝ)..2, ‖derivWithin g (Set.Icc 1 2) x‖) / |ω| :=
  ⟨fun n G hn hG => part1 g hg n G hn hG, fun ω hω => part2 g hg ω hω⟩

end MixScale
end

theorem solution : type_of% @MixScale.chk_lemma_A_4 := @MixScale.chk_lemma_A_4
