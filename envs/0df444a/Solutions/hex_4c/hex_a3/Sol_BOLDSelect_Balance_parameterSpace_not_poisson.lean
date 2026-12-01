-- Prove2me | solution 1 for BOLDSelect.Balance.parameterSpace_not_poisson
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-01T06:30:09.306368+00:00
-- url     : https://prove2.me/submissions/edd6fa0c-c847-4929-8f3f-0819c1ac95b0

import Mathlib
import Definitions.hex_d3.hex_5b.Def_BellWilliams2001_ThresholdPolicy_LargeDeviation
import Definitions.hex_fd.hex_38.Def_BOLDSelect_Balance_RateFunction
import Definitions.hex_11.hex_54.Def_BOLDSelect_Balance_Assumptions

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal

namespace BOLDSelect.Balance

lemma p6_rateI_dirac {M : ℕ} (Fam : Fin M → ℝ → Measure ℝ) (x : Fin M) (p : ℝ)
    (h : Fam x p = Measure.dirac p) (u : ℝ) (hu : u ≠ p) : rateI Fam x u p = ⊤ := by
  unfold rateI BellWilliams2001.ThresholdPolicy.legendre BellWilliams2001.ThresholdPolicy.logMGF
  rw [h]
  have hl : ∀ l : ℝ, ((l * u : ℝ) : EReal) -
      ENNReal.log (∫⁻ ω, ENNReal.ofReal (Real.exp (l * id ω)) ∂(Measure.dirac p))
      = ((l * (u - p) : ℝ) : EReal) := by
    intro l
    rw [lintegral_dirac' _ (by fun_prop), id, ENNReal.log_ofReal_of_pos (Real.exp_pos _),
      Real.log_exp, ← EReal.coe_sub]
    congr 1; ring
  simp_rw [hl]
  rw [EReal.eq_top_iff_forall_lt]
  intro y
  have hd : u - p ≠ 0 := sub_ne_zero.mpr hu
  refine lt_of_lt_of_le ?_ (le_iSup _ ((y + 1) / (u - p)))
  refine EReal.coe_lt_coe_iff.mpr ?_
  rw [div_mul_cancel₀ _ hd]
  linarith

/-- An atom `c` of the true law whose family member `Fam x c` is the point mass `δ_c`
rules out the parameter-space convention. -/
lemma p6_not_of_atom {M : ℕ} (Fam : Fin M → ℝ → Measure ℝ)
    (μ : Fin M → ℝ) (Θ : Fin M → Set ℝ) (a b : Fin M → ℝ) (x : Fin M) (c : ℝ)
    (h1 : Fam x c = Measure.dirac c) (hmass : Fam x (μ x) {c} ≠ 0) :
    ¬ ParameterSpace Fam μ Θ a b := by
  intro hΘ
  have h1Θ : c ∈ Θ x := by
    by_contra hn
    apply hmass
    exact measure_mono_null (Set.singleton_subset_iff.2 hn) ((hΘ.1 x).2.2.2)
  have hdom : (c, c) ∈ effDom Fam x :=
    hΘ.2.2 x x c h1Θ c h1Θ c (by simp)
  unfold effDom at hdom
  rw [mem_interior_iff_mem_nhds] at hdom
  have hev : ∀ᶠ t : ℝ in 𝓝 c, ((t, c) : ℝ × ℝ) ∈
      {p : ℝ × ℝ | rateI Fam x p.1 p.2 ≠ ⊤} :=
    (Continuous.prodMk_left c |>.tendsto c).eventually hdom
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 hev
  have ht := hball (y := c + ε / 2) (by
    rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos (by positivity)]; linarith)
  exact ht (p6_rateI_dirac Fam x c h1 (c + ε / 2) (by linarith))

end BOLDSelect.Balance

open BOLDSelect.Balance

theorem solution {M : ℕ} (Fam : Fin M → ℝ → Measure ℝ)
    (hFam : ∀ x θ, Fam x θ =
      if 0 < θ then (poissonMeasure θ.toNNReal).map (Nat.cast : ℕ → ℝ) else Measure.dirac θ)
    (μ : Fin M → ℝ) (Θ : Fin M → Set ℝ) (a b : Fin M → ℝ) (x : Fin M) :
    ¬ ParameterSpace Fam μ Θ a b := by
  by_cases hμ : 0 < μ x
  · refine p6_not_of_atom Fam μ Θ a b x 0 (by rw [hFam]; simp) ?_
    rw [hFam, if_pos hμ, Measure.map_apply measurable_from_nat (measurableSet_singleton 0)]
    have hpre : (Nat.cast : ℕ → ℝ) ⁻¹' {0} = {0} := by
      ext n; simp
    rw [hpre, poissonMeasure_singleton]
    simp [Real.exp_pos]
  · have hd : Fam x (μ x) = Measure.dirac (μ x) := by rw [hFam, if_neg hμ]
    refine p6_not_of_atom Fam μ Θ a b x (μ x) hd ?_
    rw [hd]; simp


