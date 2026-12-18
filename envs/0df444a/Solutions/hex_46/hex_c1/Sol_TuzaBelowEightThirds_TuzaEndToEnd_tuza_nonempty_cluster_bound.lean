-- Prove2me | solution 1 for TuzaBelowEightThirds.TuzaEndToEnd.tuza_nonempty_cluster_bound
-- status  : ACCEPTED   (prove)
-- author  : @geoboy
-- created : 2026-12-17T21:47:13.98053+00:00
-- url     : https://prove2.me/submissions/ebdd0043-5398-49cf-b7a2-3246ac2ff88b

import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Finite
import Mathlib.Combinatorics.SimpleGraph.DeleteEdges
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Std
import Definitions.hex_c7.hex_0a.Def_TuzaBelowEightThirds_Tuza
import Definitions.hex_1b.hex_22.Def_TuzaBelowEightThirds_TuzaCore_part1
import Definitions.hex_92.hex_a3.Def_TuzaBelowEightThirds_TuzaCore_part2
import Definitions.hex_8c.hex_0b.Def_TuzaBelowEightThirds_TuzaAppendixA_part1
import Definitions.hex_7e.hex_f9.Def_TuzaBelowEightThirds_TuzaAppendixB_part1
import Definitions.hex_47.hex_bf.Def_TuzaBelowEightThirds_TuzaAppendixB_part3
import Definitions.hex_c3.hex_03.Def_TuzaBelowEightThirds_TuzaAppendixB_part4
import Definitions.hex_e0.hex_80.Def_TuzaBelowEightThirds_TuzaSection34_part1
import Definitions.hex_70.hex_54.Def_TuzaBelowEightThirds_TuzaSection56
import Theorems.hex_49.hex_f0.Thm_TuzaBelowEightThirds_Tuza_Counts_combine
import Theorems.hex_ce.hex_0d.Thm_TuzaBelowEightThirds_TuzaEndToEnd_exists_lexTriple
import Theorems.hex_46.hex_52.Thm_TuzaBelowEightThirds_TuzaEndToEnd_sec56_exists_rep_priv
import Theorems.hex_ce.hex_c0.Thm_TuzaBelowEightThirds_TuzaEndToEnd_lex_covers_and_strict
import Theorems.hex_87.hex_78.Thm_TuzaBelowEightThirds_TuzaEndToEnd_sec56_switching_bound
import Theorems.hex_05.hex_7e.Thm_TuzaBelowEightThirds_TuzaEndToEnd_tuza_baseline_eight_thirds
import Theorems.hex_2e.hex_ef.Thm_TuzaBelowEightThirds_TuzaEndToEnd_sec56_free_page_bounds

open TuzaBelowEightThirds TuzaBelowEightThirds.TuzaEndToEnd
variable {V : Type*} [Fintype V] [DecidableEq V]

theorem solution (G : SimpleGraph V) [DecidableRel G.Adj]
    (hnu : 1 ≤ nu G) :
    1857 * tau G + 70 ≤ 4949 * nu G := by
  obtain ⟨lt⟩ := exists_lexTriple G
  obtain ⟨R_rep, hRep_sub, hRep_card, hRep_hinge_inj⟩ := sec56_exists_rep_priv lt
  obtain ⟨z, _, _, _, hL, _, _, hb, hlam_safe, _, hvT_ex, hstrict_fn⟩ :=
    lex_covers_and_strict lt R_rep hRep_sub hRep_card hRep_hinge_inj
  have hO_pos : 1 ≤ lt.O.card := by rw [lt.O_card_eq_nu]; exact hnu
  have hbase_G : 3 * tau G ≤ 8 * lt.O.card := by
    rw [lt.O_card_eq_nu]; exact tuza_baseline_eight_thirds G
  have hstrict : (lexCounts lt R_rep).Strict z := hstrict_fn hO_pos hbase_G
  have hcol_slack :
      8 * (lexCounts lt R_rep).tau + 1 ≤
        4 * (3 * (lexCounts lt R_rep).k + 3 * (lexCounts lt R_rep).a + (lexCounts lt R_rep).p) +
          8 * ((lexCounts lt R_rep).p - z.s - z.h) + z.boundary + z.contacts :=
    Int.add_one_le_of_lt hstrict
  obtain ⟨_, hsw_raw⟩ := sec56_switching_bound lt R_rep hRep_sub hRep_card hRep_hinge_inj
  have hsw :
      2 * (z.b + z.lam_safe) ≤
        (lexCounts lt R_rep).V + z.v_T_ex + (lexCounts lt R_rep).j +
          5 * (lexCounts lt R_rep).B - 5 * (lexCounts lt R_rep).eta := by
    rw [hb, hlam_safe, hvT_ex]
    exact hsw_raw
  have hbase_J0 :
      3 * tau (reducedFreePageGraph lt) ≤ 8 * nu (reducedFreePageGraph lt) :=
    tuza_baseline_eight_thirds (reducedFreePageGraph lt)
  obtain ⟨f, _, hf, hres_raw⟩ := sec56_free_page_bounds lt R_rep hbase_J0
  have hres :
      3 * ((lexCounts lt R_rep).tau + (lexCounts lt R_rep).p) ≤
        9 * ((lexCounts lt R_rep).a + (lexCounts lt R_rep).m) + 6 * z.L + 8 * (f - z.L) := by
    rw [hL]
    exact hres_raw
  have hcomb := Tuza.Counts.combine (lexCounts lt R_rep) z 1 hcol_slack hsw f hf hres
  dsimp only [lexCounts] at hcomb
  rw [lt.O_card_eq_nu] at hcomb
  omega
