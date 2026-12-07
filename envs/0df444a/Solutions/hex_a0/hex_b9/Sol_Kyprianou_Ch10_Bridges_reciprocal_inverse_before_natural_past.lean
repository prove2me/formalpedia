-- Prove2me | solution 1 for Kyprianou.Ch10.Bridges.reciprocal_inverse_before_natural_past
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-06T22:19:00.003535+00:00
-- url     : https://prove2.me/submissions/db3c5682-8b12-4d90-8d13-f3b298c3f8cc

import Definitions.hex_91.hex_92.Def_Kyprianou_Ch10_ConditioningRepairV2
import Theorems.hex_43.hex_0e.Thm_Kyprianou_Ch10_Bridges_levy_reciprocal_past_measurable
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic

open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology Function
set_option autoImplicit false
open Kyprianou.Ch10
open Kyprianou.Ch10.Bridges
open Kyprianou.Ch10.StageDConditioning (levyNaturalPast levyDensity)

theorem solution
    {Ω : Type*} [MeasurableSpace Ω] (X : Levy.PositiveJumpPaths Ω)
    (hX : Levy.HasLevyLaw X) (u : Mass) (r : Time) :
    MeasurableSet[levyNaturalPast X r]
      {w | Clock.inverse (Clock.reciprocal X.path w) u < (r : Mass)} := by
  let J := {q : ℚ // Real.toNNReal (q : ℝ) < r}
  let E := fun q : J => {w | u < Clock.reciprocal X.path w (Real.toNNReal (q.1 : ℝ))}
  have hMono (w : Ω) : Monotone (Clock.reciprocal X.path w) := by
    intro a b hab
    exact lintegral_mono_set (Icc_subset_Icc_right (by exact_mod_cast hab))
  have he : {w | Clock.inverse (Clock.reciprocal X.path w) u < (r : Mass)} = ⋃ q, E q := by
    ext w
    constructor
    · intro hw
      change sInf {t : Mass | t ≠ ⊤ ∧ u < Clock.reciprocal X.path w t.toNNReal} < (r : Mass) at hw
      obtain ⟨t,⟨ht,hu⟩,htr⟩ := sInf_lt_iff.mp hw
      have htr' : t.toNNReal < r := by
        rwa [← ENNReal.coe_lt_coe, ENNReal.coe_toNNReal ht]
      obtain ⟨q,hq,hq'⟩ := exists_rat_btwn (show (t.toNNReal : ℝ) < (r : ℝ) from htr')
      have hq0 : 0 ≤ (q : ℝ) := t.toNNReal.coe_nonneg.trans hq.le
      have hqlo : t.toNNReal ≤ Real.toNNReal (q : ℝ) := by
        change (t.toNNReal : ℝ) ≤ (Real.toNNReal (q : ℝ) : ℝ)
        rw [Real.coe_toNNReal _ hq0]
        exact hq.le
      have hqhi : Real.toNNReal (q : ℝ) < r := by
        change (Real.toNNReal (q : ℝ) : ℝ) < (r : ℝ)
        rwa [Real.coe_toNNReal _ hq0]
      exact mem_iUnion.mpr ⟨⟨q,hqhi⟩,hu.trans_le (hMono w hqlo)⟩
    · intro hw
      obtain ⟨q,hq⟩ := mem_iUnion.mp hw
      change Clock.inverse (Clock.reciprocal X.path w) u < (r : Mass)
      exact sInf_lt_iff.mpr ⟨(Real.toNNReal (q.1 : ℝ) : Mass),
        ⟨ENNReal.coe_ne_top,by simpa only [ENNReal.toNNReal_coe] using (show u < Clock.reciprocal X.path w (Real.toNNReal (q.1 : ℝ)) from hq)⟩,ENNReal.coe_lt_coe.mpr q.2⟩
  rw [he]
  exact MeasurableSet.iUnion (fun q => (levy_reciprocal_past_measurable X hX r _ q.2.le) measurableSet_Ioi)
