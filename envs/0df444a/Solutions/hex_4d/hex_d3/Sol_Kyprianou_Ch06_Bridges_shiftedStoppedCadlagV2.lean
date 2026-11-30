-- Prove2me | solution 1 for Kyprianou.Ch06.Bridges.shiftedStoppedCadlagV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-29T10:47:01.446032+00:00
-- url     : https://prove2.me/submissions/beef9a60-1a8a-4e55-8a34-7e657c92a812

import Mathlib.Topology.Instances.NNReal.Lemmas
import Mathlib.Topology.Algebra.Order.Group
open Set Filter
open scoped NNReal Topology
set_option autoImplicit false

/-- Shifting a càdlàg path and then freezing it at a possibly new endpoint
value preserves right continuity and all positive-time left limits. -/
theorem solution (f : NNReal → Real) (a : NNReal) (c z : Real)
    (life : WithTop NNReal)
    (hR : ∀ t, ContinuousWithinAt f (Ici t) t)
    (hL : ∀ t, 0 < t → ∃ y : Real,
      Tendsto f (nhdsWithin t (Iio t)) (𝓝 y)) :
    let g : NNReal → Real := fun r =>
      if life ≠ ⊤ ∧ life.untopD 0 ≤ r then z else f (a+r)-c
    (∀ r, ContinuousWithinAt g (Ici r) r) ∧
    (∀ r, 0 < r → ∃ y : Real, Tendsto g (nhdsWithin r (Iio r)) (𝓝 y)) := by
  classical
  dsimp only
  let g : NNReal → Real := fun r =>
    if life ≠ ⊤ ∧ life.untopD 0 ≤ r then z else f (a+r)-c
  let h : NNReal → Real := fun r => f (a+r)-c
  have hshift (r : NNReal) : ContinuousAt (fun u : NNReal => a+u) r :=
    (continuous_const.add continuous_id).continuousAt
  have hright (r : NNReal) : ContinuousWithinAt h (Ici r) r := by
    have ht : Tendsto (fun u : NNReal => a+u) (nhdsWithin r (Ici r))
        (nhdsWithin (a+r) (Ici (a+r))) :=
      tendsto_nhdsWithin_iff.mpr ⟨(hshift r).continuousWithinAt,
        by
          filter_upwards [self_mem_nhdsWithin (s := Ici r)] with u hu
          exact add_le_add_right hu a⟩
    exact ((hR (a+r)).tendsto.comp ht).sub tendsto_const_nhds
  have hleft (r : NNReal) (hr : 0 < r) :
      ∃ y : Real, Tendsto h (nhdsWithin r (Iio r)) (𝓝 y) := by
    have hpos : 0 < a+r := lt_of_lt_of_le hr (by simp [le_add_iff_nonneg_left])
    obtain ⟨y, hy⟩ := hL (a+r) hpos
    have ht : Tendsto (fun u : NNReal => a+u) (nhdsWithin r (Iio r))
        (nhdsWithin (a+r) (Iio (a+r))) :=
      tendsto_nhdsWithin_iff.mpr ⟨(hshift r).continuousWithinAt,
        by
          filter_upwards [self_mem_nhdsWithin (s := Iio r)] with u hu
          exact add_lt_add_right hu a⟩
    exact ⟨y-c, (hy.comp ht).sub tendsto_const_nhds⟩
  change (∀ r, ContinuousWithinAt g (Ici r) r) ∧
    (∀ r, 0 < r → ∃ y : Real, Tendsto g (nhdsWithin r (Iio r)) (𝓝 y))
  by_cases hl : life = ⊤
  · simpa [g, h, hl] using And.intro hright hleft
  constructor
  · intro r
    by_cases hr : life.untopD 0 ≤ r
    · have he : g r = z := by simp [g, hl, hr]
      change Tendsto g (nhdsWithin r (Ici r)) (𝓝 (g r))
      rw [he]
      apply tendsto_const_nhds.congr'
      filter_upwards [self_mem_nhdsWithin (s := Ici r)] with u hu
      simp [g, hl, hr.trans hu]
    · have hr' := lt_of_not_ge hr
      have he : g r = h r := by simp [g, h, hr]
      change Tendsto g (nhdsWithin r (Ici r)) (𝓝 (g r))
      rw [he]
      apply (hright r).tendsto.congr'
      filter_upwards [mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hr')] with u hu
      change u < life.untopD 0 at hu
      simp [g, h, not_le_of_gt hu]
  · intro r hr
    by_cases hbr : r ≤ life.untopD 0
    · obtain ⟨y, hy⟩ := hleft r hr
      refine ⟨y, hy.congr' ?_⟩
      filter_upwards [self_mem_nhdsWithin (s := Iio r)] with u hu
      simp [g, h, not_le_of_gt (hu.trans_le hbr)]
    · refine ⟨z, tendsto_const_nhds.congr' ?_⟩
      filter_upwards [mem_nhdsWithin_of_mem_nhds
        (Ioi_mem_nhds (lt_of_not_ge hbr))] with u hu
      change life.untopD 0 < u at hu
      simp [g, hl, hu.le]
