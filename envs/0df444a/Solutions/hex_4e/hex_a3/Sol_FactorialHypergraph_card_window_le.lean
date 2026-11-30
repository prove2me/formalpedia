-- Prove2me | solution 1 for FactorialHypergraph.card_window_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T23:41:36.108797+00:00
-- url     : https://prove2.me/submissions/c7abaff4-2f60-47c8-bd33-98a33d5a9164

import Definitions.hex_25.hex_e6.Def_FactorialHypergraph_A3Roots
import Definitions.hex_61.hex_3d.Def_FactorialHypergraph_A3Local

set_option autoImplicit true
open FactorialHypergraph
open Finset
namespace FactorialHypergraph
theorem _root_.solution (u s d r : ℕ) (hs : s ≤ d) :
    ((Finset.Ico u (u + s)).filter (fun t => t % d = r)).card ≤ 1 := by
  classical
  refine Finset.card_le_one.mpr ?_
  intro x hx y hy
  simp only [Finset.mem_filter, Finset.mem_Ico] at hx hy
  have hmod : x % d = y % d := by rw [hx.2, hy.2]
  have hdvd : (d : ℤ) ∣ (y : ℤ) - x := (Nat.modEq_iff_dvd (n := d) (a := x) (b := y)).mp hmod
  have := Int.eq_zero_of_abs_lt_dvd hdvd (by rw [abs_lt]; omega)
  omega
end FactorialHypergraph
