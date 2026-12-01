-- Prove2me | solution 1 for BOLDSelect.Balance.parameterSpace_not_of_dirac_one
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-01T02:26:55.857896+00:00
-- url     : https://prove2.me/submissions/c3e02b68-7a52-47b9-a746-efd129a7918b

import Mathlib
import Definitions.hex_d3.hex_5b.Def_BellWilliams2001_ThresholdPolicy_LargeDeviation
import Definitions.hex_fd.hex_38.Def_BOLDSelect_Balance_RateFunction
import Definitions.hex_11.hex_54.Def_BOLDSelect_Balance_Assumptions

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal

namespace BOLDSelect.Balance

lemma ber_rateI_dirac {M : ℕ} (Fam : Fin M → ℝ → Measure ℝ) (x : Fin M) (p : ℝ)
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

end BOLDSelect.Balance

open BOLDSelect.Balance

theorem solution {M : ℕ} (Fam : Fin M → ℝ → Measure ℝ)
    (μ : Fin M → ℝ) (Θ : Fin M → Set ℝ) (a b : Fin M → ℝ) (x : Fin M)
    (h1 : Fam x 1 = Measure.dirac 1) (hmass : Fam x (μ x) {1} ≠ 0) :
    ¬ ParameterSpace Fam μ Θ a b := by
  intro hΘ
  have h1Θ : (1 : ℝ) ∈ Θ x := by
    by_contra hn
    apply hmass
    exact measure_mono_null (Set.singleton_subset_iff.2 hn) ((hΘ.1 x).2.2.2)
  have hdom : ((1 : ℝ), (1 : ℝ)) ∈ effDom Fam x :=
    hΘ.2.2 x x 1 h1Θ 1 h1Θ 1 (by simp)
  unfold effDom at hdom
  rw [mem_interior_iff_mem_nhds] at hdom
  have hev : ∀ᶠ t : ℝ in 𝓝 1, ((t, (1 : ℝ)) : ℝ × ℝ) ∈
      {p : ℝ × ℝ | rateI Fam x p.1 p.2 ≠ ⊤} :=
    (Continuous.prodMk_left (1 : ℝ) |>.tendsto 1).eventually hdom
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 hev
  have ht := hball (y := 1 + ε / 2) (by
    rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos (by positivity)]; linarith)
  exact ht (ber_rateI_dirac Fam x 1 h1 (1 + ε / 2) (by linarith))

