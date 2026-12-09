-- Prove2me | solution 1 for Noba2021.Bridges.stieltjesSingularOtherJumpZeroAE
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T20:08:09.133231+00:00
-- url     : https://prove2.me/submissions/1119fac4-a79e-4718-86dd-97bf959b5a27

import Mathlib
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal
set_option autoImplicit false

theorem solution (A B : StieltjesFunction ℝ) (h : A.measure ⟂ₘ B.measure) :
    ∀ᵐ t ∂A.measure, B t-Function.leftLim B t=0 := by
  obtain ⟨S,hS,hA,hB⟩ := h
  have H : ∀ᵐ t ∂A.measure,t∈Sᶜ := ae_iff.mpr (by simpa only [mem_compl_iff,Classical.not_not,Set.setOf_mem_eq] using hA)
  filter_upwards [H] with t ht
  have hOne : B.measure {t}=0 := measure_mono_null (singleton_subset_iff.mpr ht) hB
  have hZ : ENNReal.ofReal (B t-Function.leftLim B t)=0 := by
    rwa [← B.measure_Icc,Icc_self]
  exact le_antisymm (ENNReal.ofReal_eq_zero.mp hZ) (sub_nonneg.mpr (B.mono.leftLim_le le_rfl))
