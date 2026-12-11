-- Prove2me | solution 1 for StableMatchingBounds.geometricLogExpectation_eq_tsum
-- status  : ACCEPTED   (prove)
-- author  : @Hikaru Wada
-- created : 2026-12-11T09:01:43.27311+00:00
-- url     : https://prove2.me/submissions/1a0eb446-cd67-4381-a9b8-99f9d0808a06

import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Distributions.Geometric
import Mathlib.Probability.Notation
import Definitions.hex_db.hex_1d.Def_StableMatchingBounds_GeometricBenchmark_Independent
import Theorems.hex_9d.hex_bf.Thm_StableMatchingBounds_geometricMeasure_prod_one_add_sum_eq

open MeasureTheory ProbabilityTheory

open scoped ENNReal

namespace StableMatchingBounds

/-- 固定した成功確率で現れる級数の各項は非負である。 -/
private theorem geometricLog_term_nonneg {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) (k : ℕ) :
    0 ≤ (k + 1 : ℝ) * x ^ 2 * (1 - x) ^ k * Real.log (k + 1 : ℝ) :=
  mul_nonneg
    (mul_nonneg (mul_nonneg (by positivity) (sq_nonneg x))
      (pow_nonneg (sub_nonneg.mpr hx.2.le) _))
    (Real.log_nonneg (le_add_of_nonneg_left (Nat.cast_nonneg k)))

/-- 失敗回数の和から計算する対数は非負である。 -/
private theorem logOneAddGeometric_nonneg (g : ℕ × ℕ) :
    0 ≤ Real.log (1 + (g.1 : ℝ) + (g.2 : ℝ)) :=
  Real.log_nonneg ((le_add_of_nonneg_right (Nat.cast_nonneg g.1)).trans
    (le_add_of_nonneg_right (Nat.cast_nonneg g.2)))

/-- 固定した成功確率での対数の非負積分を級数で表す。 -/
private theorem lintegral_logOneAddGeometric_eq_tsum {x : ℝ}
    (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    let γ := geometricMeasure ⟨x, hx.1.le, hx.2.le⟩
    (∫⁻ g : ℕ × ℕ, ENNReal.ofReal (Real.log (1 + (g.1 : ℝ) + (g.2 : ℝ))) ∂(γ.prod γ)) =
      ∑' k : ℕ, ENNReal.ofReal ((k + 1 : ℝ) * x ^ 2 * (1 - x) ^ k * Real.log (k + 1 : ℝ)) := by
  let μ := geometricMeasure ⟨x, hx.1.le, hx.2.le⟩
  let total (g : ℕ × ℕ) := g.1 + g.2
  let ν := (μ.prod μ).map total
  let value (k : ℕ) := Real.log (k + 1 : ℝ)
  have hTotal : Measurable total := Measurable.of_discrete
  have hValue : Measurable value := Measurable.of_discrete
  have hNonneg (k : ℕ) : 0 ≤ value k := by
    dsimp [value]
    exact Real.log_nonneg (le_add_of_nonneg_left (Nat.cast_nonneg k))
  have hMass (k : ℕ) :
      ν {k} = ENNReal.ofReal ((k + 1 : ℝ) * x ^ 2 * (1 - x) ^ k) := by
    change (Measure.map total (μ.prod μ)) {k} = _
    rw [Measure.map_apply hTotal (measurableSet_singleton _)]
    have hEvent : total ⁻¹' ({k} : Set ℕ) = {g : ℕ × ℕ | 1 + g.1 + g.2 = k + 1} := by
      ext g
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_setOf_eq, total]
      omega
    rw [hEvent]
    simpa only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one] using
      geometricMeasure_prod_one_add_sum_eq hx (k + 1) (Nat.zero_lt_succ k)
  change (∫⁻ g : ℕ × ℕ, ENNReal.ofReal (Real.log (1 + (g.1 : ℝ) + (g.2 : ℝ))) ∂(μ.prod μ)) = _
  have hCompose (g : ℕ × ℕ) : Real.log (1 + (g.1 : ℝ) + (g.2 : ℝ)) = value (total g) := by
    simp only [value, total, Nat.cast_add]
    congr 1
    ring
  simp_rw [hCompose]
  rw [← lintegral_map hValue.ennreal_ofReal hTotal]
  change (∫⁻ k, ENNReal.ofReal (value k) ∂ν) = _
  rw [lintegral_countable']
  simp_rw [hMass]
  apply tsum_congr
  intro k
  rw [← ENNReal.ofReal_mul (hNonneg k)]
  congr 1
  dsimp [value]
  ring

end StableMatchingBounds

open MeasureTheory ProbabilityTheory

open scoped ENNReal

open StableMatchingBounds


theorem solution {x : ℝ}
    (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    geometricLogExpectation x =
      ∑' k : ℕ, (k + 1 : ℝ) * x ^ 2 * (1 - x) ^ k * Real.log (k + 1 : ℝ) := by
  rw [geometricLogExpectation, dif_pos hx]
  have hMeas : Measurable (fun g : ℕ × ℕ => Real.log (1 + (g.1 : ℝ) + (g.2 : ℝ))) :=
    Measurable.of_discrete
  rw [integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall logOneAddGeometric_nonneg)
    hMeas.aestronglyMeasurable, lintegral_logOneAddGeometric_eq_tsum hx,
    ENNReal.tsum_toReal_eq (fun _ => ENNReal.ofReal_ne_top)]
  exact tsum_congr fun k => ENNReal.toReal_ofReal (geometricLog_term_nonneg hx k)
