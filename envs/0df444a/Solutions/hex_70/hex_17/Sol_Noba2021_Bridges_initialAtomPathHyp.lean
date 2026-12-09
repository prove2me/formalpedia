-- Prove2me | solution 1 for Noba2021.Bridges.initialAtomPathHyp
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T13:18:54.766039+00:00
-- url     : https://prove2.me/submissions/360098ab-82a1-46ea-9fe3-fd7d4a876742

import Definitions.hex_8f.hex_ef.Def_Kyprianou_Ch08_StorageSkorokhodCore
import Definitions.hex_a4.hex_a3.Def_LeanLevy_Processes_Cadlag
import Mathlib.Tactic
open Set Filter Topology ProbabilityTheory
open Kyprianou.Ch08.StorageV2.DeterministicConstruction
open scoped NNReal Topology
set_option autoImplicit false

theorem solution (X : ℝ≥0 → ℝ) (hX : IsCadlag X) (x a : ℝ) (ha : 0 < a) :
    PathHyp (fun t : ℝ => if t < 0 then 0 else x + X t.toNNReal) a := by
  let y (t : ℝ) := if t < 0 then 0 else x + X t.toNNReal
  have hn (t : ℝ) (h : t < 0) : y t = 0 := if_pos h
  have hp (t : ℝ) (h : 0 ≤ t) : y t = x + X t.toNNReal := if_neg h.not_gt
  change PathHyp y a
  refine ⟨ha, ?_, ?_, fun t ht => by rw [hn t ht]; exact ⟨le_rfl,ha.le⟩⟩
  · intro t
    by_cases ht : t < 0
    · have he : (fun _ : ℝ => (0 : ℝ)) =ᶠ[𝓝[Ici t] t] y := by
        filter_upwards [mem_nhdsWithin_of_mem_nhds (gt_mem_nhds ht)] with s hs
        exact (hn s hs).symm
      exact continuousWithinAt_const.congr_of_eventuallyEq he.symm (hn t ht)
    · have hx : ContinuousWithinAt (fun s : ℝ => x + X s.toNNReal) (Ici t) t :=
        continuousWithinAt_const.add ((hX t.toNNReal).1.comp
          continuous_real_toNNReal.continuousWithinAt (fun _ hs => Real.toNNReal_mono hs))
      have he : ∀ s ∈ Ici t, y s = x + X s.toNNReal :=
        fun s hs => hp s ((le_of_not_gt ht).trans hs)
      exact hx.congr he (hp t (le_of_not_gt ht))
  · intro t
    rcases le_or_gt t 0 with ht | ht
    · refine ⟨0, tendsto_const_nhds.congr' ?_⟩
      filter_upwards [self_mem_nhdsWithin] with s hs
      exact (hn s (hs.trans_le ht)).symm
    · obtain ⟨l,hl⟩ := (hX t.toNNReal).2
      have htime : Tendsto Real.toNNReal (𝓝[<] t) (𝓝[<] t.toNNReal) := by
        refine tendsto_nhdsWithin_iff.mpr
          ⟨continuous_real_toNNReal.continuousAt.continuousWithinAt, ?_⟩
        filter_upwards [self_mem_nhdsWithin] with s hs
        exact (Real.toNNReal_lt_toNNReal_iff ht).mpr hs
      refine ⟨x+l,(tendsto_const_nhds.add (hl.comp htime)).congr' ?_⟩
      filter_upwards [mem_nhdsWithin_of_mem_nhds (lt_mem_nhds ht)] with s hs
      exact (hp s hs.le).symm
