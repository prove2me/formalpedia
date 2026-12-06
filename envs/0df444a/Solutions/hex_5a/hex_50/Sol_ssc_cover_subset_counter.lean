-- Prove2me | solution 1 for ssc_cover_subset_counter
-- status  : ACCEPTED   (prove)
-- author  : @Soh Kumabe
-- created : 2026-12-05T04:56:21.665185+00:00
-- url     : https://prove2.me/submissions/2b463cac-0a34-4cfc-ac83-e81b5dd8056b

import Definitions.hex_ed.hex_ef.Def_SscCoverOracle
import Theorems.hex_af.hex_79.Thm_ssc_tm_counter_enumeration
private theorem decodeWord {n : ℕ} (ids : List (Fin n)) (D : Finset (Fin n)) :
    Ssc.CoverOracle.decodeSubset ids (ids.map (fun i=>decide (i∈D)))=ids.toFinset∩D := by
  induction ids with
  | nil => simp [Ssc.CoverOracle.decodeSubset]
  | cons i ids ih =>
    by_cases h : i∈D <;> ext j <;> by_cases eq : j=i <;>
      simp [Ssc.CoverOracle.decodeSubset,ih,h,eq] at *

theorem solution {n : ℕ} (W : Finset (Fin n)) :
    (∀ D⊆W,
      let word := (W.sort (·≤·)).map (fun j=>decide (j∈D))
      Ssc.CoverOracle.decodeSubset (W.sort (·≤·)) word=D ∧
      ∃ t≤1+(3*W.card+4)*Ssc.bitsValue word,
        Ssc.after Ssc.assignmentCounter (Ssc.counterInput W.card) t=some (Ssc.counterVisit word)) ∧
    ∃ t≤(3*W.card+4)*2^W.card+1,
      Ssc.HaltsUsing Ssc.assignmentCounter (Ssc.counterInput W.card) (fun bits=>bits=[]) t (W.card+2) := by
  obtain ⟨all,done⟩ := ssc_tm_counter_enumeration W.card
  refine ⟨?_,done⟩
  intro D inside
  refine ⟨?_,all _ (by simp)⟩
  rw [decodeWord,Finset.sort_toFinset,Finset.inter_eq_right.mpr inside]
