-- Prove2me | solution 2 for ContinuousLinearMap.coe_proj_u0027__p2m_3b94a6017c0d
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T06:52:10.369054+00:00
-- url     : https://prove2.me/submissions/cee0ee66-8cd8-4e06-b71e-5443a3f55558

import Mathlib.Analysis.InnerProductSpace.PiL2



open WithLp ENNReal
theorem solution (R : Type*) {ι : Type*} [Semiring R] {φ : ι → Type*}
    [∀ i, TopologicalSpace (φ i)] [∀ i, AddCommMonoid (φ i)] [∀ i, Module R (φ i)] (i : ι) :
    ⇑(ContinuousLinearMap.proj (R := R) (φ := φ) i) = fun x ↦ x i := by 
  first | rfl | (ext; rfl) | (ext _; rfl) | (ext _ _; rfl)
