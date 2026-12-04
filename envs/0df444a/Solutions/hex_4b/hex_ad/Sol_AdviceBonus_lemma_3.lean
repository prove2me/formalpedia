-- Prove2me | solution 1 for AdviceBonus.lemma_3
-- status  : ACCEPTED   (prove)
-- author  : @fl-39
-- created : 2026-12-04T21:20:58.572001+00:00
-- url     : https://prove2.me/submissions/e1935175-d936-41a5-a1b7-455061215bd6

import Mathlib
import Definitions.hex_7b.hex_f3.Def_AdviceBonus_Model
import Definitions.hex_0a.hex_51.Def_AdviceBonus_Equilibrium
import Theorems.hex_c5.hex_c6.Thm_AdviceBonus_lemma_2

open AdviceBonus

private lemma clamp01_of_mem_Icc {t : ℝ} (h : t ∈ Set.Icc (0 : ℝ) 1) : clamp01 t = t := by
  unfold clamp01
  rw [min_eq_right h.2, max_eq_right h.1]

private lemma G_zero (D : Dist) : D.G 0 = 0 := by
  simp [Dist.G, cdf]

private lemma G_half (D : Dist) : D.G (1 / 2) = 1 / 2 := by
  have h := D.symm (1 / 2) (by norm_num)
  have h1 : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
  rw [h1] at h
  change cdf D.g (1 / 2) = 1 / 2
  linarith

private lemma clamp01_mem_Icc (t : ℝ) : clamp01 t ∈ Set.Icc (0 : ℝ) 1 := by
  unfold clamp01
  exact ⟨le_max_left 0 _, max_le (by norm_num) (min_le_left 1 t)⟩

private lemma G_hasDerivWithinAt (D : Dist) {q : ℝ} (hq : q ∈ Set.Icc (0 : ℝ) 1) :
    HasDerivWithinAt D.G (D.g q) (Set.Icc 0 1) q := by
  let gExt : ℝ → ℝ := fun x => D.g (clamp01 x)
  have hgExt_cont : Continuous gExt :=
    D.continuousOn.comp_continuous (continuous_const.max (continuous_const.min continuous_id))
      clamp01_mem_Icc
  have hd : HasDerivAt (fun x => ∫ t in (0 : ℝ)..x, gExt t) (gExt q) q :=
    intervalIntegral.integral_hasDerivAt_right
      (hgExt_cont.intervalIntegrable 0 q)
      (hgExt_cont.stronglyMeasurableAtFilter MeasureTheory.volume (nhds q))
      hgExt_cont.continuousAt
  have hwd : HasDerivWithinAt (fun x => ∫ t in (0 : ℝ)..x, gExt t) (D.g q) (Set.Icc 0 1) q := by
    have hq_eq : gExt q = D.g q := by simp [gExt, clamp01_of_mem_Icc hq]
    rw [← hq_eq]
    exact hd.hasDerivWithinAt
  have heq : ∀ x ∈ Set.Icc (0 : ℝ) 1, D.G x = ∫ t in (0 : ℝ)..x, gExt t := by
    intro x hx
    unfold Dist.G cdf
    apply intervalIntegral.integral_congr
    intro t ht
    have ht_icc : t ∈ Set.Icc (0 : ℝ) 1 := Set.uIcc_subset_Icc ⟨le_rfl, zero_le_one⟩ hx ht
    simp [gExt, clamp01_of_mem_Icc ht_icc]
  exact hwd.congr heq (heq q hq)

private lemma G_hasDerivAt (D : Dist) {q : ℝ} (hq : q ∈ Set.Ioo (0 : ℝ) 1) :
    HasDerivAt D.G (D.g q) q :=
  (G_hasDerivWithinAt D ⟨hq.1.le, hq.2.le⟩).hasDerivAt (Icc_mem_nhds hq.1 hq.2)

private lemma G_continuousOn (D : Dist) : ContinuousOn D.G (Set.Icc 0 1) :=
  fun _ hq => (G_hasDerivWithinAt D hq).continuousWithinAt

private lemma g_symm (D : Dist) {q : ℝ} (hq : q ∈ Set.Ioo (0 : ℝ) 1) :
    D.g (1 - q) = D.g q := by
  have h1q : 1 - q ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith [hq.2], by linarith [hq.1]⟩
  have hd1 : HasDerivAt D.G (D.g q) q := G_hasDerivAt D hq
  have hd2 : HasDerivAt (fun x => 1 - D.G (1 - x)) (D.g (1 - q)) q := by
    have hcomp : HasDerivAt (fun x => D.G (1 - x)) (D.g (1 - q) * (-1)) q :=
      (G_hasDerivAt D h1q).comp q ((hasDerivAt_id q).const_sub 1)
    exact (hcomp.const_sub 1).congr_deriv (by ring)
  have heq : D.G =ᶠ[nhds q] fun x => 1 - D.G (1 - x) := by
    filter_upwards [Icc_mem_nhds hq.1 hq.2] with x hx
    exact D.symm x hx
  exact (hd2.congr_of_eventuallyEq heq).unique hd1

private lemma G_pos_of_pos (D : Dist) {q : ℝ} (hq : q ∈ Set.Ioc (0 : ℝ) 1) : 0 < D.G q := by
  unfold Dist.G cdf
  apply intervalIntegral.integral_pos hq.1
  · exact D.continuousOn.mono (Set.Icc_subset_Icc le_rfl hq.2)
  · intro x hx
    exact (D.pos x ⟨hx.1.le, hx.2.trans hq.2⟩).le
  · exact ⟨q, ⟨hq.1.le, le_rfl⟩, D.pos q ⟨hq.1.le, hq.2⟩⟩

theorem solution (D : Dist) :
    (∃! q : ℝ, q ∈ Set.Ioo (0 : ℝ) (1 / 2) ∧ q = 1 / 2 - 2 * D.G q / D.g q) ∧
    ∀ p c w : ℝ, 0 < w → ∀ f b : ℝ, IsSymEq D p c w (f, b) → 0 < f → 0 < b → b < w →
      q2A w (f, b) (f, b) ∈ Set.Ioo (0 : ℝ) (1 / 2) ∧
      q2A w (f, b) (f, b) = 1 / 2 - 2 * D.G (q2A w (f, b) (f, b)) / D.g (q2A w (f, b) (f, b)) ∧
      q2B w (f, b) (f, b) = 1 - q2A w (f, b) (f, b) := by
  constructor
  · -- Part 1: existence and uniqueness on (0, 1/2)
    let φ : ℝ → ℝ := fun q => q + 2 * D.G q / D.g q - 1 / 2
    have hcont : ContinuousOn φ (Set.Icc 0 (1 / 2)) := by
      have hsub : Set.Icc (0 : ℝ) (1 / 2) ⊆ Set.Icc 0 1 :=
        Set.Icc_subset_Icc le_rfl (by norm_num)
      have hG := (G_continuousOn D).mono hsub
      have hg := D.continuousOn.mono hsub
      have hg_ne : ∀ q ∈ Set.Icc (0 : ℝ) (1 / 2), D.g q ≠ 0 :=
        fun q hq => (D.pos q (hsub hq)).ne'
      exact ((continuousOn_id.add ((continuousOn_const.mul hG).div hg hg_ne)).sub continuousOn_const)
    have hφ0 : φ 0 < 0 := by
      simp [φ, G_zero]
    have hφhalf : 0 < φ (1 / 2) := by
      have hghalf : 0 < D.g (1 / 2) := D.pos (1 / 2) (by norm_num)
      have h : φ (1 / 2) = 1 / D.g (1 / 2) := by
        simp only [φ, G_half]
        ring
      rw [h]
      exact div_pos one_pos hghalf
    have h0_mem : (0 : ℝ) ∈ Set.Icc (φ 0) (φ (1 / 2)) := ⟨hφ0.le, hφhalf.le⟩
    obtain ⟨q₀, hq₀_icc, hφq₀⟩ :=
      intermediate_value_Icc (by norm_num : (0 : ℝ) ≤ 1 / 2) hcont h0_mem
    have hq₀_ioo : q₀ ∈ Set.Ioo (0 : ℝ) (1 / 2) := by
      refine ⟨lt_of_le_of_ne hq₀_icc.1 ?_, lt_of_le_of_ne hq₀_icc.2 ?_⟩
      · intro h; rw [← h] at hφq₀; linarith
      · intro h; rw [h] at hφq₀; linarith
    have hmono : StrictMonoOn φ (Set.Ioo (0 : ℝ) (1 / 2)) := by
      intro x hx y hy hxy
      have hx1 : x ∈ Set.Ioo (0 : ℝ) 1 := ⟨hx.1, by linarith [hx.2]⟩
      have hy1 : y ∈ Set.Ioo (0 : ℝ) 1 := ⟨hy.1, by linarith [hy.2]⟩
      have h1y_ico : 1 - y ∈ Set.Ico (0 : ℝ) 1 := ⟨by linarith [hy.2], by linarith [hy.1]⟩
      have h1x_ico : 1 - x ∈ Set.Ico (0 : ℝ) 1 := ⟨by linarith [hx.2], by linarith [hx.1]⟩
      have hhaz := D.hazard h1y_ico h1x_ico (by linarith)
      dsimp only at hhaz
      have hsym_y : 1 - cdf D.g (1 - y) = D.G y := by
        have h := D.symm y ⟨hy1.1.le, hy1.2.le⟩
        change cdf D.g y = 1 - cdf D.g (1 - y) at h
        exact h.symm
      have hsym_x : 1 - cdf D.g (1 - x) = D.G x := by
        have h := D.symm x ⟨hx1.1.le, hx1.2.le⟩
        change cdf D.g x = 1 - cdf D.g (1 - x) at h
        exact h.symm
      rw [g_symm D hy1, g_symm D hx1, hsym_y, hsym_x] at hhaz
      have hGx : 0 < D.G x := G_pos_of_pos D ⟨hx1.1, hx1.2.le⟩
      have hGy : 0 < D.G y := G_pos_of_pos D ⟨hy1.1, hy1.2.le⟩
      have hgx : 0 < D.g x := D.pos x ⟨hx1.1.le, hx1.2.le⟩
      have hgy : 0 < D.g y := D.pos y ⟨hy1.1.le, hy1.2.le⟩
      have hcross : D.g y * D.G x ≤ D.g x * D.G y := by
        rwa [div_le_div_iff₀ hGy hGx] at hhaz
      have hratio : D.G x / D.g x ≤ D.G y / D.g y := by
        rw [div_le_div_iff₀ hgx hgy]
        linarith
      dsimp only [φ]
      have h2 : 2 * D.G x / D.g x ≤ 2 * D.G y / D.g y := by
        rw [mul_div_assoc, mul_div_assoc]
        linarith
      linarith
    refine ⟨q₀, ⟨hq₀_ioo, by dsimp only [φ] at hφq₀; linarith⟩, ?_⟩
    rintro q ⟨hq_ioo, hq_eq⟩
    have hφq : φ q = 0 := by dsimp only [φ]; linarith
    rcases lt_trichotomy q q₀ with hlt | heq | hgt
    · exact absurd (hmono hq_ioo hq₀_ioo hlt) (by rw [hφq, hφq₀]; exact lt_irrefl 0)
    · exact heq
    · exact absurd (hmono hq₀_ioo hq_ioo hgt) (by rw [hφq, hφq₀]; exact lt_irrefl 0)
  · -- Part 2: symmetric equilibrium characterization
    intro p c w hw f b heq hf hb hbw
    have hlem2 := AdviceBonus.lemma_2 D p c w hw f b heq hf hb hbw
    have hdiv_pos : 0 < b / (2 * w) := div_pos hb (by linarith)
    have hdiv_lt : b / (2 * w) < 1 / 2 := by
      rw [div_lt_div_iff₀ (by linarith) (by norm_num)]
      linarith
    set a := q2A w (f, b) (f, b)
    have ha_val : a = 1 / 2 - b / (2 * w) := by
      unfold a q2A
      rw [clamp01_of_mem_Icc (by simp only [sub_self, zero_add]; exact ⟨by linarith, by linarith⟩)]
      ring
    have hq2B_val : q2B w (f, b) (f, b) = 1 / 2 + b / (2 * w) := by
      unfold q2B
      have hmem : 1 / 2 - (f - f - b) / (2 * w) ∈ Set.Icc (0 : ℝ) 1 := by
        have heq' : 1 / 2 - (f - f - b) / (2 * w) = 1 / 2 + b / (2 * w) := by ring
        rw [heq']; exact ⟨by linarith, by linarith⟩
      rw [clamp01_of_mem_Icc hmem]
      ring
    refine ⟨?_, ?_, ?_⟩
    · rw [ha_val]; exact ⟨by linarith, by linarith⟩
    · have hw_ne : w ≠ 0 := hw.ne'
      have hsub : b / (2 * w) = 2 * D.G a / D.g a := by
        have hb' : b = 4 * D.G a / D.g a * w := hlem2
        rw [hb']
        field_simp [hw_ne]
        ring
      exact ha_val.trans (by rw [hsub])
    · rw [ha_val, hq2B_val]; ring
