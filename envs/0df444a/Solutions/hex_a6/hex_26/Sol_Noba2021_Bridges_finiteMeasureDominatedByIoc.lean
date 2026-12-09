-- Prove2me | solution 1 for Noba2021.Bridges.finiteMeasureDominatedByIoc
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T20:42:58.396844+00:00
-- url     : https://prove2.me/submissions/f21f9127-aad0-402c-9df8-8305dcc7799c

import Theorems.hex_bd.hex_76.Thm_Noba2021_Bridges_finiteMeasureCumulativeStieltjes
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal
set_option autoImplicit false

theorem solution (μ ν : Measure ℝ) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : ∀ s t : ℝ, s≤t → μ (Ioc s t)≤ν (Ioc s t)) : μ≤ν := by
  obtain ⟨A,_,hA⟩ := Noba2021.Bridges.finiteMeasureCumulativeStieltjes μ
  obtain ⟨B,_,hB⟩ := Noba2021.Bridges.finiteMeasureCumulativeStieltjes ν
  let f (t : ℝ) := B t-A t
  have hm : Monotone f := by
    intro s t hst
    have H := h s t hst
    rw [← hA,← hB,A.measure_Ioc,B.measure_Ioc] at H
    have ht := (ENNReal.ofReal_le_ofReal_iff (sub_nonneg.mpr (B.mono hst))).mp H
    unfold f
    linarith
  let C : StieltjesFunction ℝ := ⟨f,hm,fun t => (B.right_continuous t).sub (A.right_continuous t)⟩
  have H : A+C=B := by
    ext x
    change A x+(B x-A x)=B x
    ring
  have He : μ+C.measure=ν := by
    rw [← hA,← StieltjesFunction.measure_add,H,hB]
  exact He ▸ Measure.le_add_right le_rfl
