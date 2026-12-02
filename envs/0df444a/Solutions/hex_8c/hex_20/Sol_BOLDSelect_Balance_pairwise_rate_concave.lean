-- Prove2me | solution 1 for BOLDSelect.Balance.pairwise_rate_concave
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-01T07:40:02.289436+00:00
-- url     : https://prove2.me/submissions/aa2e4a76-b775-4b87-ba51-90b676fd5e4d

import Mathlib
import Definitions.hex_d3.hex_5b.Def_BellWilliams2001_ThresholdPolicy_LargeDeviation
import Definitions.hex_fd.hex_38.Def_BOLDSelect_Balance_RateFunction

open MeasureTheory ProbabilityTheory Set Finset Filter Topology
open scoped ENNReal NNReal

namespace BOLDSelect.Balance

end BOLDSelect.Balance

open BOLDSelect.Balance

theorem solution {M : ℕ} (Fam : Fin M → ℝ → Measure ℝ) (μ : Fin M → ℝ)
    (xstar : Fin M) (α β : Fin M → ℝ) (hα : ∀ x, 0 ≤ α x) (hβ : ∀ x, 0 ≤ β x)
    (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    (∀ x, ENNReal.ofReal t * (⨅ v ∈ Icc (μ x) (μ xstar),
          ENNReal.ofReal (α xstar) * rateE Fam xstar v (μ xstar) +
            ENNReal.ofReal (α x) * rateE Fam x v (μ x)) +
        ENNReal.ofReal (1 - t) * (⨅ v ∈ Icc (μ x) (μ xstar),
          ENNReal.ofReal (β xstar) * rateE Fam xstar v (μ xstar) +
            ENNReal.ofReal (β x) * rateE Fam x v (μ x)) ≤
        ⨅ v ∈ Icc (μ x) (μ xstar),
          ENNReal.ofReal (t * α xstar + (1 - t) * β xstar) * rateE Fam xstar v (μ xstar) +
            ENNReal.ofReal (t * α x + (1 - t) * β x) * rateE Fam x v (μ x)) ∧
    ENNReal.ofReal t * (⨅ x ∈ univ.erase xstar, ⨅ v ∈ Icc (μ x) (μ xstar),
          ENNReal.ofReal (α xstar) * rateE Fam xstar v (μ xstar) +
            ENNReal.ofReal (α x) * rateE Fam x v (μ x)) +
        ENNReal.ofReal (1 - t) * (⨅ x ∈ univ.erase xstar, ⨅ v ∈ Icc (μ x) (μ xstar),
          ENNReal.ofReal (β xstar) * rateE Fam xstar v (μ xstar) +
            ENNReal.ofReal (β x) * rateE Fam x v (μ x)) ≤
      ⨅ x ∈ univ.erase xstar, ⨅ v ∈ Icc (μ x) (μ xstar),
          ENNReal.ofReal (t * α xstar + (1 - t) * β xstar) * rateE Fam xstar v (μ xstar) +
            ENNReal.ofReal (t * α x + (1 - t) * β x) * rateE Fam x v (μ x) := by
  have ht1' : 0 ≤ 1 - t := by linarith
  have hsplit : ∀ z, ENNReal.ofReal (t * α z + (1 - t) * β z) =
      ENNReal.ofReal t * ENNReal.ofReal (α z) + ENNReal.ofReal (1 - t) * ENNReal.ofReal (β z) := by
    intro z
    rw [ENNReal.ofReal_add (mul_nonneg ht0 (hα z)) (mul_nonneg ht1' (hβ z)),
      ENNReal.ofReal_mul ht0, ENNReal.ofReal_mul ht1']
  have hpair : ∀ x, ENNReal.ofReal t * (⨅ v ∈ Icc (μ x) (μ xstar),
          ENNReal.ofReal (α xstar) * rateE Fam xstar v (μ xstar) +
            ENNReal.ofReal (α x) * rateE Fam x v (μ x)) +
        ENNReal.ofReal (1 - t) * (⨅ v ∈ Icc (μ x) (μ xstar),
          ENNReal.ofReal (β xstar) * rateE Fam xstar v (μ xstar) +
            ENNReal.ofReal (β x) * rateE Fam x v (μ x)) ≤
        ⨅ v ∈ Icc (μ x) (μ xstar),
          ENNReal.ofReal (t * α xstar + (1 - t) * β xstar) * rateE Fam xstar v (μ xstar) +
            ENNReal.ofReal (t * α x + (1 - t) * β x) * rateE Fam x v (μ x) := by
    intro x
    refine le_iInf₂ fun v hv => ?_
    have e : ENNReal.ofReal (t * α xstar + (1 - t) * β xstar) * rateE Fam xstar v (μ xstar) +
        ENNReal.ofReal (t * α x + (1 - t) * β x) * rateE Fam x v (μ x) =
        ENNReal.ofReal t * (ENNReal.ofReal (α xstar) * rateE Fam xstar v (μ xstar) +
            ENNReal.ofReal (α x) * rateE Fam x v (μ x)) +
          ENNReal.ofReal (1 - t) * (ENNReal.ofReal (β xstar) * rateE Fam xstar v (μ xstar) +
            ENNReal.ofReal (β x) * rateE Fam x v (μ x)) := by
      rw [hsplit, hsplit]; ring
    rw [e]
    gcongr
    · exact iInf₂_le v hv
    · exact iInf₂_le v hv
  refine ⟨hpair, ?_⟩
  refine le_iInf₂ fun x hx => le_trans ?_ (hpair x)
  gcongr
  · exact iInf₂_le x hx
  · exact iInf₂_le x hx


