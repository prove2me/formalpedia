-- Prove2me | solution 1 for Noba2021.Bridges.stoppedCoordinatePathHyp
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T13:19:10.83994+00:00
-- url     : https://prove2.me/submissions/760200e7-2550-411a-b1fd-b3131cc81c6f

import Definitions.hex_8f.hex_ef.Def_Kyprianou_Ch08_StorageSkorokhodCore
import Mathlib.Tactic
open Set Filter Topology
open Kyprianou.Ch08.StorageV2.DeterministicConstruction
open scoped Topology
set_option autoImplicit false

theorem solution (y : ℝ → ℝ) (a T : ℝ) (hy : PathHyp y a) (hT : 0 ≤ T) :
    PathHyp (fun s => y (min s T)) a := by
  refine ⟨hy.pos, ?_, ?_, ?_⟩
  · intro t
    have hc : Continuous (fun s : ℝ => min s T) := continuous_id.min continuous_const
    exact (hy.rc (min t T)).comp (f := fun s : ℝ => min s T) (x := t) hc.continuousWithinAt
      (fun s hs => show min t T ≤ min s T from min_le_min_right T hs)
  · intro t
    by_cases ht : t ≤ T
    · obtain ⟨l,hl⟩ := hy.ll t
      refine ⟨l, hl.congr' ?_⟩
      filter_upwards [self_mem_nhdsWithin] with s hs
      rw [min_eq_left (hs.le.trans ht)]
    · refine ⟨y T, tendsto_const_nhds.congr' ?_⟩
      filter_upwards [mem_nhdsWithin_of_mem_nhds (lt_mem_nhds (lt_of_not_ge ht))] with s hs
      rw [min_eq_right hs.le]
  · intro s hs
    rw [min_eq_left (hs.le.trans hT)]
    exact hy.neg s hs
