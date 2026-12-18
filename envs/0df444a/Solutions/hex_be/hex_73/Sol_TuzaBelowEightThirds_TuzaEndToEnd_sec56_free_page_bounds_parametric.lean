-- Prove2me | solution 1 for TuzaBelowEightThirds.TuzaEndToEnd.sec56_free_page_bounds_parametric
-- status  : ACCEPTED   (prove)
-- author  : @geoboy
-- created : 2026-12-17T21:45:08.39123+00:00
-- url     : https://prove2.me/submissions/3e9d5d21-595e-4990-8732-2ecab5e9635a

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
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Definitions.hex_c7.hex_0a.Def_TuzaBelowEightThirds_Tuza
import Definitions.hex_1b.hex_22.Def_TuzaBelowEightThirds_TuzaCore_part1
import Definitions.hex_92.hex_a3.Def_TuzaBelowEightThirds_TuzaCore_part2
import Definitions.hex_8c.hex_0b.Def_TuzaBelowEightThirds_TuzaAppendixA_part1
import Definitions.hex_7e.hex_f9.Def_TuzaBelowEightThirds_TuzaAppendixB_part1
import Definitions.hex_c3.hex_03.Def_TuzaBelowEightThirds_TuzaAppendixB_part4
import Definitions.hex_70.hex_54.Def_TuzaBelowEightThirds_TuzaSection56
import Theorems.hex_a8.hex_4e.Thm_TuzaBelowEightThirds_TuzaEndToEnd_sec56_free_page_witness

open TuzaBelowEightThirds TuzaBelowEightThirds.TuzaEndToEnd
open Finset
variable {V : Type*} [DecidableEq V]

theorem solution [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (lt : LexTriple G)
    (R_rep : Finset (Finset V))
    {a0 b0 : ℕ}
    (hJ0 : a0 * tau (reducedFreePageGraph lt) ≤ b0 * nu (reducedFreePageGraph lt)) :
    let c : Tuza.Counts := {
      k := lt.O.card
      tau := tau G
      a := lt.A.card
      p := lt.Q.card
      m := lt.P.card
      u := (touchedPairedRoots lt.O lt.A (Q lt.O lt.P)).card
      v := (R_rep ∩ links lt.O lt.A (Q lt.O lt.P)).card
      j := (H_L lt).card
    }
    ∃ f : ℤ,
      f = ((Q_L lt).card : ℤ) + (nu (reducedFreePageGraph lt) : ℤ) ∧
      f ≤ c.d + 9 * c.eta - c.a + c.u + 2 * (c.m - c.p) + c.t ∧
      f ≤ c.u + 2 * c.j + 2 * c.B - 5 * c.eta ∧
      (a0 : ℤ) * (c.tau + c.p) ≤
        (3 * (a0 : ℤ)) * (c.a + c.m) + (2 * (a0 : ℤ)) * ((Q_L lt).card : ℤ) +
          (b0 : ℤ) * (f - ((Q_L lt).card : ℤ)) := by
  intro c
  obtain ⟨F, _, _, hF_card, hf1, hf2, hcov_J0⟩ := sec56_free_page_witness lt R_rep
  refine ⟨(F.card : ℤ), by exact_mod_cast hF_card, hf1, hf2, ?_⟩
  have hmul_nat :
      a0 * (tau G + lt.Q.card) ≤
        a0 * (3 * (lt.A.card + lt.P.card) + 2 * (Q_L lt).card + tau (reducedFreePageGraph lt)) :=
    Nat.mul_le_mul_left a0 hcov_J0
  have hcomb_nat :
      a0 * (tau G + lt.Q.card) ≤
        3 * a0 * (lt.A.card + lt.P.card) + 2 * a0 * (Q_L lt).card +
          b0 * nu (reducedFreePageGraph lt) := by
    calc
      a0 * (tau G + lt.Q.card)
          ≤ a0 * (3 * (lt.A.card + lt.P.card) + 2 * (Q_L lt).card) +
              a0 * tau (reducedFreePageGraph lt) := by
        simpa [Nat.mul_add] using hmul_nat
      _ ≤ a0 * (3 * (lt.A.card + lt.P.card) + 2 * (Q_L lt).card) +
            b0 * nu (reducedFreePageGraph lt) :=
        Nat.add_le_add_left hJ0 _
      _ = 3 * a0 * (lt.A.card + lt.P.card) + 2 * a0 * (Q_L lt).card +
            b0 * nu (reducedFreePageGraph lt) := by
        ring
  have hcomb_int :
      (a0 : ℤ) * ((tau G : ℤ) + (lt.Q.card : ℤ)) ≤
        (3 * (a0 : ℤ)) * ((lt.A.card : ℤ) + (lt.P.card : ℤ)) +
          (2 * (a0 : ℤ)) * ((Q_L lt).card : ℤ) +
          (b0 : ℤ) * (nu (reducedFreePageGraph lt) : ℤ) := by
    exact_mod_cast hcomb_nat
  have hdiff : (F.card : ℤ) - ((Q_L lt).card : ℤ) = (nu (reducedFreePageGraph lt) : ℤ) := by
    omega
  rw [hdiff]
  exact hcomb_int
