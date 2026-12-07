-- Prove2me | solution 1 for Kyprianou.Ch10.ProgenyClock.real_cadlag_driver_bounded_above_on_finite_interval
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-07T16:48:17.902856+00:00
-- url     : https://prove2.me/submissions/0d5b3f3d-e9cf-43dd-a189-1116ccde62d5

import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Instances.NNReal.Lemmas

open Set Filter
open scoped ENNReal NNReal Topology
open Kyprianou.Ch10
set_option autoImplicit false

theorem solution
    (f l : Time → ℝ)
    (hR : ∀ t : Time, ContinuousWithinAt f (Ici t) t)
    (hL : ∀ t : Time, 0 < t → Tendsto f (nhdsWithin t (Iio t)) (𝓝 (l t)))
    (b : Time) :
    ∃ M : ℝ, ∀ t ≤ b, f t ≤ M := by
  let U (M : ℝ) : Set Time := interior {t | f t < M}
  have localBound (t : Time) : ∃ M : ℝ, t ∈ U M := by
    let M : ℝ := max (f t) (l t) + 1
    have hr : f t < M := lt_add_of_le_of_pos (le_max_left _ _) zero_lt_one
    have hl : l t < M := lt_add_of_le_of_pos (le_max_right _ _) zero_lt_one
    have hR' : {s | f s < M} ∈ nhdsWithin t (Ici t) :=
      (hR t).eventually (gt_mem_nhds hr)
    have hL' : {s | f s < M} ∈ nhdsWithin t (Iio t) := by
      by_cases ht : 0 < t
      · exact (hL t ht).eventually (gt_mem_nhds hl)
      · have ht0 : t = 0 := le_antisymm (le_of_not_gt ht) zero_le
        simp [ht0]
    have hJ : {s | f s < M} ∈ nhdsWithin t (Iio t ∪ Ici t) := by
      rw [nhdsWithin_union,mem_sup]
      exact ⟨hL',hR'⟩
    refine ⟨M,mem_interior_iff_mem_nhds.mpr ?_⟩
    have hAll : Iio t ∪ Ici t = (univ : Set Time) := by
      ext s
      simp only [mem_union,mem_Iio,mem_Ici,mem_univ,iff_true]
      exact lt_or_ge s t
    simpa [hAll] using hJ
  have hCover : Icc (0 : Time) b ⊆ ⋃ M, U M := fun t _ => mem_iUnion.mpr (localBound t)
  have hDir : Directed (· ⊆ ·) U := by
    intro M N
    refine ⟨max M N, interior_mono ?_,interior_mono ?_⟩
    · exact fun t ht => (show f t < M from ht).trans_le (le_max_left M N)
    · exact fun t ht => (show f t < N from ht).trans_le (le_max_right M N)
  obtain ⟨M,hM⟩ := (isCompact_Icc : IsCompact (Icc (0 : Time) b)).elim_directed_cover
    U (fun _ => isOpen_interior) hCover hDir
  refine ⟨M,?_⟩
  intro t ht
  have hI : t ∈ interior {s | f s < M} := hM ⟨zero_le,ht⟩
  have hF : t ∈ {s | f s < M} := interior_subset hI
  exact (show f t < M from hF).le

