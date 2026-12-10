-- Prove2me | solution 1 for Mata2024.Bridges.stieltjesStepAtZero
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-10T18:41:56.361013+00:00
-- url     : https://prove2.me/submissions/44b965fc-e50b-4117-a813-14ea5196c845

import Mathlib
open MeasureTheory Set Filter Function
open scoped ENNReal Topology
set_option autoImplicit false

theorem solution (δ : ℝ) (hδ : 0 ≤ δ) :
    ∃ D : StieltjesFunction ℝ, (∀ t, D t = if t < 0 then 0 else δ) ∧
      D.measure = ENNReal.ofReal δ • Measure.dirac (0:ℝ) := by
  let f (t : ℝ) := if t < 0 then 0 else δ
  have hm : Monotone f := by
    intro s t hst
    by_cases h : s < 0
    · by_cases ht : t < 0 <;> simp [f,h,ht,hδ]
    · have ht : ¬t < 0 := fun h' => h (hst.trans_lt h')
      simp [f,h,ht]
  have hr (t : ℝ) : ContinuousWithinAt f (Ici t) t := by
    by_cases ht : t < 0
    · apply (continuousWithinAt_const (b := (0:ℝ))).congr_of_eventuallyEq_of_mem _ (mem_Ici.mpr le_rfl)
      filter_upwards [mem_nhdsWithin_of_mem_nhds (gt_mem_nhds ht)] with u hu
      simp [f,hu]
    · exact (continuousWithinAt_const (b := δ)).congr (fun _ hs =>
        if_neg (not_lt.mpr ((le_of_not_gt ht).trans hs))) (if_neg ht)
  let D : StieltjesFunction ℝ := ⟨f,hm,hr⟩
  refine ⟨D,fun _ => rfl,?_⟩
  apply Measure.ext_of_Ioc'
  · intro l u h
    rw [D.measure_Ioc]
    exact ENNReal.ofReal_ne_top
  · intro l u h
    rw [D.measure_Ioc,Measure.smul_apply,smul_eq_mul,Measure.dirac_apply' _ measurableSet_Ioc]
    change ENNReal.ofReal (f u-f l) = ENNReal.ofReal δ*(Ioc l u).indicator (fun _ => (1:ℝ≥0∞)) 0
    by_cases hl : l < 0 <;> by_cases hu : u < 0
    · simp [f,hl,hu,Set.indicator_apply]
    · simp [f,hl,hu,Set.indicator_apply,le_of_not_gt hu]
    · exact False.elim (hl (h.trans hu))
    · simp [f,hl,hu,Set.indicator_apply]
