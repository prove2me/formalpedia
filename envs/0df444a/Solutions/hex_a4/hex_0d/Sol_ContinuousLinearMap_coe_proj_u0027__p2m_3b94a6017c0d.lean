-- Prove2me | solution 1 for ContinuousLinearMap.coe_proj_u0027__p2m_3b94a6017c0d
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-11-28T13:01:19.201411+00:00
-- url     : https://prove2.me/submissions/b05ba3a6-131b-4ad0-b868-7b86fee5e91b

import Mathlib

open WithLp ENNReal

theorem solution (R : Type*) {ι : Type*} [Semiring R] {φ : ι → Type*}
    [∀ i, TopologicalSpace (φ i)] [∀ i, AddCommMonoid (φ i)] [∀ i, Module R (φ i)] (i : ι) :
    ⇑(ContinuousLinearMap.proj (R := R) (φ := φ) i) = fun x ↦ x i := by aesop

