-- Prove2me | solution 1 for ssc_cover_stream_optimum
-- status  : ACCEPTED   (prove)
-- author  : @Soh Kumabe
-- created : 2026-12-05T05:38:43.289191+00:00
-- url     : https://prove2.me/submissions/5c563f0b-b754-446d-b5b8-df68003c0105

import Definitions.hex_c1.hex_1a.Def_SscCoverOptimum
import Theorems.hex_c5.hex_90.Thm_ssc_sparse_cover_cost_witness
import Theorems.hex_e8.hex_57.Thm_ssc_set_cover_sparse_stream
import Theorems.hex_96.hex_12.Thm_ssc_cover_parameter_capacity

open Ssc Ssc.CoverOptimum Ssc.CoverParameters

theorem solution {n m : ℕ} (sets : Fin m→Finset (Fin n)) (k : ℕ) (arity : ∀j,(sets j).card≤k) :
    coverAnswer sets (CoverMinimum.finalValue n (value sets (parts sets k) (n+1))) := by
  obtain ⟨_,_,all_⟩ := ssc_set_cover_sparse_stream sets arity (dPos n m k) (ssc_cover_parameter_capacity n m k)
  have step (C : Finset (Fin m)) (a r : ℕ) :
      visit sets C a≤r ↔ a≤r ∨ CoverMinimum.budget (CoverRestrict.restricted sets C) r := by
    rw [visit,CoverMinimum.minimum]
    exact or_congr_right (ssc_sparse_cover_cost_witness (CoverRestrict.restricted sets C) (groupsPos n) r).symm
  apply CoverMinimum.answer
  intro r hr
  rw [characterized sets step,or_iff_right (by omega : ¬n+1≤r)]
  simp only [CoverRestrict.budget,parts,limitEq]
  exact (all_ r).symm
