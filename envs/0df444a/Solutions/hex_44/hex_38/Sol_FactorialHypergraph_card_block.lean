-- Prove2me | solution 1 for FactorialHypergraph.card_block
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T23:43:21.424103+00:00
-- url     : https://prove2.me/submissions/0545027d-b4bd-471e-8b94-ee29cb52c2a7

import Definitions.hex_25.hex_e6.Def_FactorialHypergraph_A3Roots
import Definitions.hex_61.hex_3d.Def_FactorialHypergraph_A3Local
import Theorems.hex_b9.hex_0e.Thm_FactorialHypergraph_card_window

set_option autoImplicit true
open FactorialHypergraph
open Finset
namespace FactorialHypergraph
theorem _root_.solution (d r : ℕ) (hd : 0 < d) (hr : r < d) (q : ℕ) : ∀ u s : ℕ,
    ((Finset.Ico u (u + (d * q + s))).filter (fun t => t % d = r)).card
      = q + ((Finset.Ico (u + d * q) (u + d * q + s)).filter (fun t => t % d = r)).card := by
  induction q with
  | zero => intro u s; simp
  | succ n ih =>
    intro u s
    have hsplit : Finset.Ico u (u + (d * (n + 1) + s))
        = Finset.Ico u (u + d) ∪ Finset.Ico (u + d) (u + (d * (n + 1) + s)) := by
      rw [Finset.Ico_union_Ico_eq_Ico (by omega) (by nlinarith)]
    have hdisj : Disjoint (Finset.Ico u (u + d)) (Finset.Ico (u + d) (u + (d * (n + 1) + s))) :=
      Finset.Ico_disjoint_Ico_consecutive _ _ _
    classical
    rw [hsplit, Finset.filter_union,
      Finset.card_union_of_disjoint (Finset.disjoint_filter_filter hdisj),
      card_window u d r hd hr]
    have harg : u + (d * (n + 1) + s) = (u + d) + (d * n + s) := by ring
    rw [harg, ih (u + d) s]
    have hrw : u + d + d * n = u + d * (n + 1) := by ring
    rw [hrw]
    omega
end FactorialHypergraph
