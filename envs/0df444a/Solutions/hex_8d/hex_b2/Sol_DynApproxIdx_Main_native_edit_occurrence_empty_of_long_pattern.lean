-- Prove2me | solution 1 for DynApproxIdx.Main.native_edit_occurrence_empty_of_long_pattern
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-13T15:06:03.404159+00:00
-- url     : https://prove2.me/submissions/86e122c7-9309-4f92-9030-0e6d6b13c04c

import Definitions.hex_8c.hex_46.Def_DynApproxIdx_Main_Index
import Theorems.hex_64.hex_22.Thm_DynApproxIdx_Main_native_edit_distance_length_lower_bound

theorem solution : ∀ (k : ℕ) (P T : List ℕ), T.length + k < P.length →
    PMEdits.Main.Occ k P T = ∅ := by
  intro k P T h
  ext i
  constructor
  · intro hi
    rcases hi with ⟨_, e, _, heT, hed⟩
    have hfrag : (PMEdits.Main.frag T i e).length ≤ T.length := by
      simp [PMEdits.Main.frag]
    have hdist := DynApproxIdx.Main.native_edit_distance_length_lower_bound P (PMEdits.Main.frag T i e)
    omega
  · simp
