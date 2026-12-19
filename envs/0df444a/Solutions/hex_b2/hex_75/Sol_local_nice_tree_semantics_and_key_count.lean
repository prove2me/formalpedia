-- Prove2me | solution 1 for local_nice_tree_semantics_and_key_count
-- status  : ACCEPTED   (prove)
-- author  : @hao jia
-- created : 2026-12-19T02:36:54.30223+00:00
-- url     : https://prove2.me/submissions/68d460a8-e76a-40b9-808e-3912fdb80b91

import Definitions.hex_96.hex_f5.Def_P06_LocalBagDP

open scoped BigOperators

/-- Every node of the finite local-bag tree computes the exact ordinary
polynomial represented by its selector table; the live Boolean key count is
exactly exponential in the combined bag size. -/
theorem local_nice_tree_semantics_and_key_count
    {R : Type*} [CommRing R] {C V : Type*}
    [Fintype C] [DecidableEq C] [Fintype V] [DecidableEq V]
    (x z : V → R) (hz : ∀ v, z v = -(x v * x v + x v))
    {Bv : Finset V} {Bc : Finset C}
    (t : P06LocalBagDP.LocalTree C V Bv Bc) :
    (∀ s, IncidenceIPS.tensorRepresent x
      (P06LocalBagDP.eval x z t s) = P06LocalBagDP.ordinaryMeaning x t s) ∧
      Fintype.card (P06LocalBagDP.SupportedKeys Bv Bc) =
        2 ^ (Bv.card + Bc.card) := by
  exact P06LocalBagDP.local_nice_tree_semantics_and_key_count x z hz t

/-- Contract root declaration required by the package publisher. -/
theorem solution
    {R : Type*} [CommRing R] {C V : Type*}
    [Fintype C] [DecidableEq C] [Fintype V] [DecidableEq V]
    (x z : V → R) (hz : ∀ v, z v = -(x v * x v + x v))
    {Bv : Finset V} {Bc : Finset C}
    (t : P06LocalBagDP.LocalTree C V Bv Bc) :
    (∀ s, IncidenceIPS.tensorRepresent x
      (P06LocalBagDP.eval x z t s) = P06LocalBagDP.ordinaryMeaning x t s) ∧
      Fintype.card (P06LocalBagDP.SupportedKeys Bv Bc) =
        2 ^ (Bv.card + Bc.card) := by
  exact local_nice_tree_semantics_and_key_count x z hz t

#check _root_.solution
#print axioms _root_.solution
