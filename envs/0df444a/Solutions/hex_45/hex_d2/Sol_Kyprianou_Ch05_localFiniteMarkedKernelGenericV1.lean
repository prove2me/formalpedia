-- Prove2me | solution 1 for Kyprianou.Ch05.localFiniteMarkedKernelGenericV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-27T16:26:37.506781+00:00
-- url     : https://prove2.me/submissions/f261f751-1500-4c0a-9265-232712da0fb0

import Mathlib
open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal
set_option autoImplicit false

/-- Generic mark-space extension: localFiniteMarkedKernel. -/
theorem solution
    {E : Type} [MeasurableSpace E]
    {Omega : Type} [MeasurableSpace Omega] (P : Measure Omega)
    (R : Omega → Measure (Real × E))
    (hR : ∀ S : Set (Real × E), MeasurableSet S →
      Measurable (fun w => R w S))
    (U : Set (Real × E)) (hU : MeasurableSet U)
    (hFin : ∀ᵐ w ∂P, R w U ≠ ⊤) :
    ∃ κ : ProbabilityTheory.Kernel Omega (Real × E),
      (∀ w, IsFiniteMeasure (κ w)) ∧
      (∀ᵐ w ∂P, κ w = (R w).restrict U) := by
  classical
  let R' : Omega → Measure (Real × E) := fun w =>
    if R w U = ⊤ then 0 else (R w).restrict U
  have hR' : Measurable R' := by
    apply Measure.measurable_of_measurable_coe
    intro S hS
    have hEq : (fun w => R' w S) =
        fun w => if R w U = ⊤ then 0 else R w (S ∩ U) := by
      funext w
      by_cases hw : R w U = ⊤ <;> simp [R', hw, Measure.restrict_apply hS]
    rw [hEq]
    exact Measurable.ite ((hR U hU) (measurableSet_singleton ⊤))
      measurable_const (hR _ (hS.inter hU))
  let κ : ProbabilityTheory.Kernel Omega (Real × E) := ⟨R', hR'⟩
  refine ⟨κ, ?_, ?_⟩
  · intro w
    constructor
    change R' w Set.univ < ⊤
    by_cases hw : R w U = ⊤
    · simp [R', hw]
    · simpa [R', hw] using lt_top_iff_ne_top.mpr hw
  · filter_upwards [hFin] with w hw
    change R' w = _
    simp [R', hw]
