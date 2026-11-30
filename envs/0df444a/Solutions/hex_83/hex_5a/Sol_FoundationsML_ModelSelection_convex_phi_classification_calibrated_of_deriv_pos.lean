-- Prove2me | solution 1 for FoundationsML.ModelSelection.convex_phi_classification_calibrated_of_deriv_pos
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T07:13:06.628387+00:00
-- url     : https://prove2.me/submissions/cb7ddc72-6d9e-4c51-b668-b4ffdf2fa040

import Mathlib
import Definitions.hex_d4.hex_25.Def_FoundationsML_ModelSelection_BayesScore
import Definitions.hex_54.hex_ad.Def_FoundationsML_ModelSelection_PhiLossPointwise
import Definitions.hex_c8.hex_a2.Def_FoundationsML_ModelSelection_ExpectedPhiLoss
import Definitions.hex_40.hex_e9.Def_FoundationsML_ModelSelection_ScoringRisk

open MeasureTheory FoundationsML.ModelSelection Filter Topology

theorem solution {X : Type*} (η : X → ℝ) (Φ : ℝ → ℝ)
    (hΦconv : ConvexOn ℝ Set.univ Φ) (d : ℝ) (hd : HasDerivAt Φ d 0) (hdpos : 0 < d)
    (x : X) (hη : η x ∈ Set.Icc (0 : ℝ) 1) :
    (1 / 2 < η x →
      (∃ u₀ > 0, PhiLossPointwise η Φ x u₀ < PhiLossPointwise η Φ x 0) ∧
      ∀ u ≤ 0, PhiLossPointwise η Φ x 0 ≤ PhiLossPointwise η Φ x u) ∧
    (η x < 1 / 2 →
      (∃ u₀ < 0, PhiLossPointwise η Φ x u₀ < PhiLossPointwise η Φ x 0) ∧
      ∀ u ≥ 0, PhiLossPointwise η Φ x 0 ≤ PhiLossPointwise η Φ x u) := by
  obtain ⟨h0, h1⟩ := hη
  set g : ℝ → ℝ := fun u => PhiLossPointwise η Φ x u with hg
  have hgc : ConvexOn ℝ Set.univ g := by
    have hneg : ConvexOn ℝ Set.univ (fun u => Φ (-u)) := by
      have := hΦconv.comp_linearMap (-LinearMap.id : ℝ →ₗ[ℝ] ℝ)
      simpa [Function.comp_def] using this
    have := (hneg.smul h0).add (hΦconv.smul (show 0 ≤ 1 - η x by linarith))
    exact this
  have hneg_d : HasDerivAt (fun u => Φ (-u)) (-d) 0 := by
    have h2 : HasDerivAt (fun u : ℝ => -u) (-1) 0 := hasDerivAt_neg 0
    have h3 : HasDerivAt Φ d (-0) := by simpa using hd
    have := h3.comp (0 : ℝ) h2
    simpa [Function.comp_def] using this
  have hgd : HasDerivAt g ((1 - 2 * η x) * d) 0 := by
    have := (hneg_d.const_mul (η x)).add (hd.const_mul (1 - η x))
    have e : (1 - 2 * η x) * d = η x * -d + (1 - η x) * d := by ring
    rw [e]; exact this
  refine ⟨fun hgt => ⟨?_, ?_⟩, fun hlt => ⟨?_, ?_⟩⟩
  · have hneg' : (1 - 2 * η x) * d < 0 := mul_neg_of_neg_of_pos (by linarith) hdpos
    have hev := (hgd.tendsto_slope_zero_right.eventually (gt_mem_nhds hneg')).and
      self_mem_nhdsWithin
    obtain ⟨t, ht1, ht2⟩ := hev.exists
    have ht2' : 0 < t := ht2
    refine ⟨t, ht2', ?_⟩
    simp only [smul_eq_mul, zero_add] at ht1
    have : g t - g 0 < 0 := by
      by_contra hc; push Not at hc
      have := mul_nonneg (inv_nonneg.mpr ht2'.le) hc
      linarith
    simp only [g] at this
    linarith
  · intro u hu
    rcases hu.lt_or_eq with hu | hu
    · have hs := hgc.slope_le_of_hasDerivAt (Set.mem_univ u) (Set.mem_univ 0) hu hgd
      have hneg' : (1 - 2 * η x) * d < 0 := mul_neg_of_neg_of_pos (by linarith) hdpos
      rw [slope_def_field] at hs
      have hden : 0 < 0 - u := by linarith
      have : (g 0 - g u) / (0 - u) < 0 := lt_of_le_of_lt hs hneg'
      have : g 0 - g u < 0 := by
        by_contra hc; push Not at hc
        have := div_nonneg hc hden.le
        linarith
      simp only [g] at this
      linarith
    · rw [hu]
  · have hpos' : 0 < (1 - 2 * η x) * d := mul_pos (by linarith) hdpos
    have hev := (hgd.tendsto_slope_zero_left.eventually (lt_mem_nhds hpos')).and
      self_mem_nhdsWithin
    obtain ⟨t, ht1, ht2⟩ := hev.exists
    have ht2' : t < 0 := ht2
    refine ⟨t, ht2', ?_⟩
    simp only [smul_eq_mul, zero_add] at ht1
    have : g t - g 0 < 0 := by
      by_contra hc; push Not at hc
      have := mul_nonpos_of_nonpos_of_nonneg (inv_nonpos.mpr ht2'.le) hc
      linarith
    simp only [g] at this
    linarith
  · intro u hu
    rcases hu.lt_or_eq with hu | hu
    · have hs := hgc.le_slope_of_hasDerivAt (Set.mem_univ 0) (Set.mem_univ u) hu hgd
      have hpos' : 0 < (1 - 2 * η x) * d := mul_pos (by linarith) hdpos
      rw [slope_def_field] at hs
      have hden : 0 < u - 0 := by linarith
      have : 0 < (g u - g 0) / (u - 0) := lt_of_lt_of_le hpos' hs
      have : 0 < g u - g 0 := by
        by_contra hc; push Not at hc
        have := div_nonpos_of_nonpos_of_nonneg hc hden.le
        linarith
      simp only [g] at this
      linarith
    · rw [← hu]
