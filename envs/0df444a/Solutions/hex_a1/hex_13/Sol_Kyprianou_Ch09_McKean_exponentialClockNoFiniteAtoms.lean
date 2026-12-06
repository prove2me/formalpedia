-- Prove2me | solution 1 for Kyprianou.Ch09.McKean.exponentialClockNoFiniteAtoms
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-05T18:49:21.759313+00:00
-- url     : https://prove2.me/submissions/fee97a26-e933-44bc-a02f-2865feab6549

import Mathlib.MeasureTheory.Constructions.BorelSpace.WithTop
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.Topology.Instances.NNReal.Lemmas
import Mathlib.Topology.Order.DenselyOrdered
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.Linarith

open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology
set_option autoImplicit false

/-- The exponential survival law has no finite atoms. The conclusion
allows an infinite clock and so also applies when the rate is zero. -/
theorem solution (M : Measure (WithTop ℝ≥0)) [IsProbabilityMeasure M] (q : ℝ)
    (hM : ∀ s : ℝ≥0, M (Set.Ioi (s : WithTop ℝ≥0)) =
      ENNReal.ofReal (Real.exp (-q * (s : ℝ)))) :
    ∀ s : ℝ≥0, M {(s : WithTop ℝ≥0)} = 0 := by
  have hR (s : ℝ≥0) : M.real (Set.Ioi (s : WithTop ℝ≥0)) =
      Real.exp (-q * (s : ℝ)) := by
    rw [Measure.real_def, hM, ENNReal.toReal_ofReal (Real.exp_nonneg _)]
  intro s
  apply (measureReal_eq_zero_iff (by finiteness)).mp
  by_cases hs : s = 0
  · subst s
    have hEq : ({((0 : ℝ≥0) : WithTop ℝ≥0)} : Set (WithTop ℝ≥0)) =
        (Ioi ((0 : ℝ≥0) : WithTop ℝ≥0))ᶜ := by
      ext u
      simp only [Set.mem_compl_iff, Set.mem_Ioi, Set.mem_singleton_iff, not_lt]
      exact ⟨fun h => h.le, fun h => le_antisymm h bot_le⟩
    rw [hEq, probReal_compl_eq_one_sub measurableSet_Ioi, hR]
    simp
  · have hpos : (0 : ℝ≥0) < s := bot_lt_iff_ne_bot.mpr hs
    have : (𝓝[Iio s] s).NeBot := nhdsLT_neBot_of_exists_lt ⟨0,hpos⟩
    have hle (r : ℝ≥0) (hr : r < s) :
        M.real {(s : WithTop ℝ≥0)} + Real.exp (-q * (s : ℝ)) ≤
          Real.exp (-q * (r : ℝ)) := by
      have hd : Disjoint ({(s : WithTop ℝ≥0)} : Set (WithTop ℝ≥0)) (Ioi ↑s) := by
        refine Set.disjoint_left.mpr ?_
        intro u hu hgt
        rw [Set.mem_singleton_iff.mp hu] at hgt
        exact lt_irrefl (s : WithTop ℝ≥0) (Set.mem_Ioi.mp hgt)
      rw [← hR, ← hR, ← measureReal_union hd measurableSet_Ioi]
      refine measureReal_mono ?_ (measure_ne_top M _)
      intro u hu
      have hrs := WithTop.coe_lt_coe.mpr hr
      rcases hu with hu | hu
      · exact (Set.mem_singleton_iff.mp hu) ▸ hrs
      · exact hrs.trans hu
    have hCont : Continuous fun r : ℝ≥0 => Real.exp (-q * (r : ℝ)) :=
      Real.continuous_exp.comp (continuous_const.mul continuous_subtype_val)
    have hLim := ge_of_tendsto
      (hCont.continuousAt.continuousWithinAt (s := Iio s)).tendsto
      ((show ∀ᶠ r : ℝ≥0 in 𝓝[Iio s] s, r < s from self_mem_nhdsWithin).mono hle)
    exact le_antisymm (by linarith) measureReal_nonneg
