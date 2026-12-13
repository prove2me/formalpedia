-- Prove2me | solution 1 for KLP2012.Bridges.prefixNonnegativeMeasurable
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-13T17:51:14.751863+00:00
-- url     : https://prove2.me/submissions/29595648-d1b6-4f3b-8186-16a01cc370ba

import Mathlib
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology
noncomputable section
set_option autoImplicit false

theorem solution {Ω : Type*} [mΩ : MeasurableSpace Ω] {𝓕 : Filtration ℝ≥0 mΩ}
    (U : ℝ≥0 → Ω → ℝ) (hUm : Adapted 𝓕 U)
    (hU : ∀ ω t, ContinuousWithinAt (fun u=>U u ω) (Ici t) t) (s : ℝ≥0) (hs : 0<s) :
    MeasurableSet[𝓕 s] {ω | ∀ u : ℝ≥0, 0 < u → u ≤ s → 0 ≤ U u ω} := by
  letI : MeasurableSpace Ω := 𝓕 s
  let A := {ω : Ω | 0≤U s ω} ∩ ⋂ r : ℚ, {ω | 0 < r ∧ (r:ℝ).toNNReal < s → 0≤U (r:ℝ).toNNReal ω}
  have hA : MeasurableSet A := by
    have H (t : ℝ≥0) (ht : t ≤ s) : MeasurableSet {ω : Ω | 0≤U t ω} :=
      measurableSet_le measurable_const ((hUm t).mono (𝓕.mono ht) le_rfl)
    apply (H s le_rfl).inter
    apply MeasurableSet.iInter
    intro r
    by_cases h : 0<r ∧ (r:ℝ).toNNReal<s
    · simp only [h,true_and,true_implies]
      exact H _ h.2.le
    · simp [h]
  have e : {ω | ∀ u : ℝ≥0, 0 < u → u ≤ s → 0 ≤ U u ω} = A := by
    ext ω
    constructor
    · intro H
      refine ⟨H s hs le_rfl,mem_iInter.mpr ?_⟩
      intro r hr
      have hr0 : (0:ℝ)<(r:ℝ) := by exact_mod_cast hr.1
      exact H _ (Real.toNNReal_pos.mpr hr0) hr.2.le
    · intro H u hu hus
      rcases hus.eq_or_lt with he | hlt
      · rw [he]; exact H.1
      by_contra! hNeg
      have hE := (hU ω u) (Iio_mem_nhds hNeg)
      obtain ⟨e,he,hBall⟩ := Metric.mem_nhdsWithin_iff.mp hE
      let y : ℝ := min (s:ℝ) ((u:ℝ)+e)
      obtain ⟨r,hr,hy⟩ := exists_rat_btwn (show (u:ℝ)<y from
        lt_min (NNReal.coe_lt_coe.mpr hlt) (lt_add_of_pos_right _ he))
      have hr0 : 0<(r:ℝ) := u.2.trans_lt hr
      have hrt : (r:ℝ).toNNReal<s := NNReal.coe_lt_coe.mp (by
        rw [Real.coe_toNNReal _ hr0.le]
        exact hy.trans_le (min_le_left _ _))
      have h1 := (mem_iInter.mp H.2 r) ⟨by exact_mod_cast hr0,hrt⟩
      have h2 := hBall (show (r:ℝ).toNNReal∈Metric.ball u e∩Ici u from by
        constructor
        · rw [Metric.mem_ball,NNReal.dist_eq,Real.coe_toNNReal _ hr0.le,abs_of_pos (sub_pos.mpr hr)]
          linarith [hy.trans_le (min_le_right _ _)]
        · exact mem_Ici.mpr (NNReal.coe_le_coe.mp (by rw [Real.coe_toNNReal _ hr0.le]; exact hr.le)))
      exact (not_lt_of_ge h1) h2
  exact e.symm ▸ hA
