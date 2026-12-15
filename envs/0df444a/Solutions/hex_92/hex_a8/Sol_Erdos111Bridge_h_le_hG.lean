-- Prove2me | solution 1 for Erdos111Bridge.h_le_hG
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-15T20:02:38.181076+00:00
-- url     : https://prove2.me/submissions/052032a3-3cf1-48a4-9d91-7bae80945dab

import Mathlib
import Definitions.hex_f8.hex_44.Def_E111_Bridge
import Theorems.hex_4c.hex_09.Thm_Erdos111Bridge_bipartizationNumber_le
import Theorems.hex_7b.hex_c6.Thm_Erdos111Bridge_bddAbove_hG_set

universe u 

open Filter Cardinal SimpleGraph Set
open scoped Cardinal
open Erdos111Bridge
open Plasma FC
variable {V : Type*} {G : SimpleGraph V}
theorem solution (G : SimpleGraph V) (n : ℕ) (hn : 1 ≤ n) : h G n ≤ hG G n := by
  set B := {k : ℕ | ∃ H : G.Subgraph, H.verts.Finite ∧ H.verts.ncard = n ∧
    bipartizationNumber H = k}
  by_cases hB : BddAbove B ∧ B.Nonempty
  · obtain ⟨H, hfin, hcard, hk⟩ := Nat.sSup_mem hB.2 hB.1
    have : h G n = bipartizationNumber H := hk.symm
    rw [this]
    refine (bipartizationNumber_le H hfin).trans ?_
    exact le_csSup (bddAbove_hG_set n hn) ⟨H.verts, hcard, rfl⟩
  · have : h G n = 0 := by
      rcases not_and_or.1 hB with hb | hne
      · exact Nat.sSup_of_not_bddAbove hb
      · rw [Set.not_nonempty_iff_eq_empty] at hne
        show sSup B = 0
        rw [hne]; exact csSup_empty
    rw [this]
    exact Nat.zero_le _
