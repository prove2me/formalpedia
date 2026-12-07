-- Prove2me | solution 1 for Kyprianou.Ch10.Bridges.actualClockSurvivalProbabilityPositive
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-06T09:47:38.038577+00:00
-- url     : https://prove2.me/submissions/642265ed-f10b-4106-841e-107de5c14407

import Definitions.hex_91.hex_92.Def_Kyprianou_Ch10_ConditioningRepairV2

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology
open Kyprianou.Ch10.StageDConditioning

private theorem expClockIic (q e : Time) (hq : 0 < q) :
    expMeasure (q : ℝ) (Iic (e : ℝ)) =
      ENNReal.ofReal (1 - Real.exp (-((q : ℝ) * (e : ℝ)))) := by
  have hq' : 0 < (q : ℝ) := by exact_mod_cast hq
  letI := isProbabilityMeasure_expMeasure hq'
  have h := cdf_expMeasure_eq hq' (e : ℝ)
  rw [cdf_eq_real, if_pos e.coe_nonneg] at h
  simpa only [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)] using
    congrArg ENNReal.ofReal h

/-- Any positive-mass event with a positive survival margin gives a
strictly positive denominator for conditioning through the clock. -/
private theorem clockSurvival_pos_of_margin {Ω : Type*} [MeasurableSpace Ω]
    (X : Kyprianou.Ch10.Levy.PositiveJumpPaths Ω)
    (μ : Measure Ω) (q e : Time) (hq : 0 < q) (he : 0 < e)
    (hmargin : 0 < μ {ω | (e : Mass) <
      Kyprianou.Ch10.Levy.firstStrictNegative X.path ω}) :
    0 < (expClockProduct μ q) (clockSurvival X) := by
  have hsub : {ω | (e : Mass) < Kyprianou.Ch10.Levy.firstStrictNegative X.path ω}
        ×ˢ Iic (e : ℝ) ⊆ clockSurvival X := by
    rintro ⟨ω,r⟩ ⟨hω,hr⟩
    have hr' : Real.toNNReal r ≤ e := by
      rw [Real.toNNReal_le_iff_le_coe]
      exact hr
    exact lt_of_le_of_lt (ENNReal.coe_le_coe.mpr hr') hω
  have hqe : 0 < (q : ℝ) * (e : ℝ) := mul_pos (by exact_mod_cast hq) (by exact_mod_cast he)
  have hq' : 0 < (q : ℝ) := by exact_mod_cast hq
  letI := isProbabilityMeasure_expMeasure hq'
  have hc : 0 < expMeasure (q : ℝ) (Iic (e : ℝ)) := by
    rw [expClockIic q e hq, ENNReal.ofReal_pos, sub_pos, Real.exp_lt_one_iff]
    linarith
  apply lt_of_lt_of_le _ (measure_mono hsub)
  rw [expClockProduct, Measure.prod_prod]
  exact ENNReal.mul_pos hmargin.ne' hc.ne'

/-- A positive initial value and right continuity give a positive margin
before the first negative passage on each such path. -/
private theorem positive_start_has_margin {Ω : Type*} [MeasurableSpace Ω]
    (X : Kyprianou.Ch10.Levy.PositiveJumpPaths Ω) (ω : Ω)
    (hleft : 0 < X.path 0 ω)
    (hcont : Tendsto (fun s : Time => X.path s ω)
      (nhdsWithin (0 : Time) (Ici 0)) (nhds (X.path 0 ω))) :
    ∃ e : Time, 0 < e ∧
      (e : Mass) < Kyprianou.Ch10.Levy.firstStrictNegative X.path ω := by
  have hN := hcont.eventually (lt_mem_nhds hleft)
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhdsWithin_iff.mp hN
  let e : Time := Real.toNNReal (r / 2)
  have heR : (e : ℝ) = r / 2 := Real.coe_toNNReal _ (by positivity)
  have he : 0 < e := by exact_mod_cast (show 0 < (e : ℝ) by rw [heR]; positivity)
  refine ⟨e, he, lt_of_lt_of_le (b := (Real.toNNReal (r * 3 / 4) : Mass)) ?_ ?_⟩
  · rw [ENNReal.coe_lt_coe, ← NNReal.coe_lt_coe, heR, Real.coe_toNNReal _ (by positivity)]
    linarith
  · apply le_sInf
    intro t ht
    rw [← ENNReal.coe_toNNReal ht.1, ENNReal.coe_le_coe]
    by_contra h
    have hdist : dist t.toNNReal (0 : Time) < r := by
      rw [NNReal.dist_eq, NNReal.coe_zero, sub_zero, abs_of_nonneg t.toNNReal.coe_nonneg]
      have hh := NNReal.coe_lt_coe.mpr (lt_of_not_ge h)
      rw [Real.coe_toNNReal _ (by positivity)] at hh
      linarith
    have hp : 0 < X.path t.toNNReal ω :=
      hball ⟨Metric.mem_ball.mpr hdist, mem_Ici.mpr bot_le⟩
    exact (not_lt_of_ge hp.le) ht.2

/-- For the actual Lévy input, survival through an independent clock has a
nonzero denominator at every positive rate. -/
theorem solution {Ω : Type*} [MeasurableSpace Ω]
    (X : Kyprianou.Ch10.Levy.PositiveJumpPaths Ω)
    (hX : Kyprianou.Ch10.Levy.HasLevyLaw X) (x q : Time)
    (hx : 0 < x) (hq : 0 < q) :
    0 < (expClockProduct (X.law (x : ℝ)) q) (clockSurvival X) := by
  let e : ℕ → Time := fun n => (1 / ((n : Time) + 1))
  let E : ℕ → Set Ω := fun n => {ω | (e n : Mass) <
    Kyprianou.Ch10.Levy.firstStrictNegative X.path ω}
  have he (n : ℕ) : 0 < e n := by dsimp [e]; positivity
  have hcover : {ω | X.path 0 ω = (x : ℝ)} ⊆ ⋃ n, E n := by
    intro ω hw
    change X.path 0 ω = (x : ℝ) at hw
    obtain ⟨a, ha, hτ⟩ := positive_start_has_margin X ω
      (by rw [hw]; exact_mod_cast hx) (hX.1 ω 0)
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt (show (0 : ℝ) < (a : ℝ) from by exact_mod_cast ha)
    have hsmall : e n < a := by
      apply NNReal.coe_lt_coe.mp
      simpa only [e, NNReal.coe_div, NNReal.coe_one, NNReal.coe_add, NNReal.coe_natCast] using hn
    exact mem_iUnion.mpr ⟨n, lt_trans (ENNReal.coe_lt_coe.mpr hsmall) hτ⟩
  have hex : ∃ n, 0 < X.law (x : ℝ) (E n) := by
    by_contra! hno
    have hzero : X.law (x : ℝ) (⋃ n, E n) = 0 :=
      measure_iUnion_null_iff.mpr (fun n => bot_unique (hno n))
    have hle := measure_mono (μ := X.law (x : ℝ)) hcover
    rw [X.initial, hzero] at hle
    exact not_le_of_gt zero_lt_one hle
  obtain ⟨n, hn⟩ := hex
  exact clockSurvival_pos_of_margin X _ q (e n) hq (he n) hn

