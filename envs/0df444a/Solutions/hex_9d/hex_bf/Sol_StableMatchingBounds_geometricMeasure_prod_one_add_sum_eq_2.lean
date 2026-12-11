-- Prove2me | solution 2 for StableMatchingBounds.geometricMeasure_prod_one_add_sum_eq
-- status  : ACCEPTED   (prove)
-- author  : @Hikaru Wada
-- created : 2026-12-11T09:01:14.484639+00:00
-- url     : https://prove2.me/submissions/8e76acbe-7f4b-4cde-a266-522b5f66182a

import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Distributions.Geometric
import Mathlib.Probability.Notation
import Definitions.hex_db.hex_1d.Def_StableMatchingBounds_GeometricBenchmark_Independent

open MeasureTheory ProbabilityTheory

open scoped ENNReal

namespace StableMatchingBounds

/-- 幾何分布における失敗回数 `k` の確率質量。 -/
private theorem geometricMeasure_singleton {x : ℝ}
    (hx : x ∈ Set.Ioo (0 : ℝ) 1) (k : ℕ) :
    geometricMeasure ⟨x, hx.1.le, hx.2.le⟩ {k} = ENNReal.ofReal ((1 - x) ^ k * x) := by
  exact ProbabilityTheory.geometricMeasure_singleton
    (p := ⟨x, hx.1.le, hx.2.le⟩) (fun h => hx.1.ne' (congrArg Subtype.val h)) k

end StableMatchingBounds

open MeasureTheory ProbabilityTheory

open scoped ENNReal

open StableMatchingBounds


theorem solution {x : ℝ}
    (hx : x ∈ Set.Ioo (0 : ℝ) 1) (j : ℕ) (hj : 0 < j) :
    let μ := geometricMeasure ⟨x, hx.1.le, hx.2.le⟩
    (μ.prod μ) {g : ℕ × ℕ | 1 + g.1 + g.2 = j} =
      ENNReal.ofReal ((j : ℝ) * x ^ 2 * (1 - x) ^ (j - 1)) := by
  let μ := geometricMeasure ⟨x, hx.1.le, hx.2.le⟩
  letI : IsProbabilityMeasure μ := inferInstance
  let cell (a : ℕ) : Set (ℕ × ℕ) := {(a, j - 1 - a)}
  have hEvent : {g : ℕ × ℕ | 1 + g.1 + g.2 = j} =
      ⋃ a ∈ Finset.range j, cell a := by
    ext g
    rcases g with ⟨a, b⟩
    simp only [Set.mem_setOf_eq, Set.mem_iUnion, Finset.mem_range, cell,
      Set.mem_singleton_iff, Prod.mk.injEq]
    constructor
    · intro h
      exact ⟨a, by omega, rfl, by omega⟩
    · rintro ⟨c, hc, rfl, rfl⟩
      omega
  have hDisjoint : (↑(Finset.range j) : Set ℕ).PairwiseDisjoint cell := by
    intro a _ b _ hab
    exact Set.disjoint_left.mpr (fun g hga hgb =>
      hab ((congrArg Prod.fst (Set.mem_singleton_iff.mp hga)).symm.trans
        (congrArg Prod.fst (Set.mem_singleton_iff.mp hgb))))
  have hCell (a : ℕ) (ha : a ∈ Finset.range j) :
      (μ.prod μ) (cell a) = ENNReal.ofReal (x ^ 2 * (1 - x) ^ (j - 1)) := by
    have ha' := Finset.mem_range.mp ha
    change (μ.prod μ) ({(a, j - 1 - a)} : Set (ℕ × ℕ)) = _
    rw [← Set.singleton_prod_singleton, Measure.prod_prod]
    change (geometricMeasure ⟨x, hx.1.le, hx.2.le⟩ {a}) *
      (geometricMeasure ⟨x, hx.1.le, hx.2.le⟩ {j - 1 - a}) = _
    rw [geometricMeasure_singleton hx, geometricMeasure_singleton hx,
      ← ENNReal.ofReal_mul (mul_nonneg (pow_nonneg (sub_nonneg.mpr hx.2.le) _) hx.1.le)]
    congr 1
    calc
      (1 - x) ^ a * x * ((1 - x) ^ (j - 1 - a) * x) =
          x ^ 2 * ((1 - x) ^ a * (1 - x) ^ (j - 1 - a)) := by ring
      _ = x ^ 2 * (1 - x) ^ (j - 1) := by
        rw [← pow_add, show a + (j - 1 - a) = j - 1 by omega]
  change (μ.prod μ) {g : ℕ × ℕ | 1 + g.1 + g.2 = j} = _
  rw [hEvent, measure_biUnion_finset hDisjoint (fun a _ => measurableSet_singleton _)]
  calc
    (∑ a ∈ Finset.range j, (μ.prod μ) (cell a)) =
        ∑ _a ∈ Finset.range j, ENNReal.ofReal (x ^ 2 * (1 - x) ^ (j - 1)) :=
      Finset.sum_congr rfl hCell
    _ = _ := by
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
        ← ENNReal.ofReal_mul (Nat.cast_nonneg j)]
      congr 1
      ring
