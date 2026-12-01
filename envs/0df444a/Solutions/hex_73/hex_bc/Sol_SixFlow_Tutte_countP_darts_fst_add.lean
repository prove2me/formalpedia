-- Prove2me | solution 1 for SixFlow.Tutte.countP_darts_fst_add
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T21:54:04.978612+00:00
-- url     : https://prove2.me/submissions/963bb2a0-b1cc-47d2-bfb8-aa8c953b1fa5

module
public import Mathlib
public import Definitions.hex_37.hex_43.Def_ThreeFlowLib_SixFlowTutte

set_option autoImplicit true
@[expose] public section
public section
open Finset SimpleGraph
attribute [local instance low] Classical.propDecidable
open SixFlow
open SixFlow.Tutte
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
namespace SixFlow.Tutte
theorem _root_.solution {u w : V} (p : G.Walk u w) (v : V) :
    (p.darts.countP (fun d => decide (d.fst = v)) : ℤ) + (if w = v then 1 else 0) =
      (p.darts.countP (fun d => decide (d.snd = v)) : ℤ) + (if u = v then 1 else 0) := by
  induction p with
  | nil => simp
  | cons h q ih =>
    rename_i a b c
    simp only [Walk.darts_cons, List.countP_cons, Nat.cast_add]
    by_cases hav : a = v <;> by_cases hbv : b = v <;> simp_all <;> omega
end SixFlow.Tutte
