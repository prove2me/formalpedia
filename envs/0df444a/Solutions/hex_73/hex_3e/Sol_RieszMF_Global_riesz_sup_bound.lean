-- Prove2me | solution 1 for RieszMF.Global.riesz_sup_bound
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-01T16:16:09.891972+00:00
-- url     : https://prove2.me/submissions/e142c085-40f5-42f3-a093-3e832d2b42ff

import Mathlib
import Definitions.hex_bb.hex_56.Def_RieszMF_Global_Setting
import Theorems.hex_e0.hex_3d.Thm_RieszMF_Global_lemma_2_3

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal ENNReal

open RieszMF.Global in
theorem solution :
    ∀ (d : ℕ) (s : ℝ), 3 ≤ d → 0 ≤ s → s < (d : ℝ) - 2 →
    ∃ C : ℝ, 0 < C ∧
    ∀ μ : RieszMF.Linear.E d → ℝ, IsProbDensity μ →
      supNorm (RieszMF.Linear.rieszPot d ((d : ℝ) - s - 1) μ) ≤ C * supNorm μ ^ ((s + 1) / d) := by
  intro d s hd hs hsd
  have hd1 : (1 : ℕ) ≤ d := by omega
  have hdR : (3 : ℝ) ≤ d := by exact_mod_cast hd
  obtain ⟨C, hC⟩ := lemma_2_3 d ((d : ℝ) - s - 1) hd1 (by linarith) (by linarith) ⊤
    (by simp)
  refine ⟨max C 1, by positivity, ?_⟩
  intro μ hμ
  obtain ⟨hμinf, hμint, hμnn, hμ1⟩ := hμ
  have h1 : (eLpNorm μ 1 volume).toReal = 1 := by
    rw [← hμ1]
    rw [eLpNorm_one_eq_lintegral_enorm]
    rw [integral_eq_lintegral_of_nonneg_ae hμnn hμint.aestronglyMeasurable]
    congr 1
    apply lintegral_congr_ae
    filter_upwards [hμnn] with x hx
    rw [Real.enorm_eq_ofReal hx]
  have hexp : ((d : ℝ) - ((d : ℝ) - s - 1)) / ((d : ℝ) * (1 - (⊤ : ℝ≥0∞)⁻¹.toReal)) = (s + 1) / d := by
    simp; ring_nf
  have hb := (hC μ (memLp_one_iff_integrable.2 hμint) hμinf).2
  simp only [hexp, h1, Real.one_rpow, mul_one] at hb
  have hS : 0 ≤ supNorm μ ^ ((s + 1) / d) := Real.rpow_nonneg ENNReal.toReal_nonneg _
  have hb' : ∀ x, ‖RieszMF.Linear.rieszPot d ((d : ℝ) - s - 1) μ x‖ ≤ max C 1 * supNorm μ ^ ((s + 1) / d) := by
    intro x
    rw [Real.norm_eq_abs]
    exact (hb x).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hS)
  unfold supNorm
  have hB : 0 ≤ max C 1 * supNorm μ ^ ((s + 1) / d) := mul_nonneg (by positivity) hS
  have := eLpNormEssSup_le_of_ae_bound (μ := volume) (Filter.Eventually.of_forall hb')
  rw [← eLpNorm_exponent_top] at this
  exact ENNReal.toReal_le_of_le_ofReal hB this
