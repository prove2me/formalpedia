-- Prove2me | solution 3 for ContinuousLinearMap.coe_proj_u0027__p2m_3b94a6017c0d
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T09:15:46.877557+00:00
-- url     : https://prove2.me/submissions/61f96194-6ed1-4eee-9301-c1b552195d18

import Mathlib.Analysis.InnerProductSpace.PiL2



open WithLp ENNReal
theorem solution (R : Type*) {ι : Type*} [Semiring R] {φ : ι → Type*}
    [∀ i, TopologicalSpace (φ i)] [∀ i, AddCommMonoid (φ i)] [∀ i, Module R (φ i)] (i : ι) :
    ⇑(ContinuousLinearMap.proj (R := R) (φ := φ) i) = fun x ↦ x i := by
  first
  | rfl
  | simp
  | simp_all
  | (ext; simp)
  | (dsimp; try rfl; try simp)
  | ring
  | omega
  | grind
  | aesop
