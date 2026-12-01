-- Prove2me | solution 1 for SixFlow.Tutte.sum_filter_symm
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T21:54:04.034743+00:00
-- url     : https://prove2.me/submissions/28464ecf-4c47-4e01-b3b8-f1d13ea73acc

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
theorem _root_.solution {M : Type*} [AddCommMonoid M] (f : G.Dart → M) (v : V) :
    ∑ d ∈ univ.filter (fun d : G.Dart ↦ d.fst = v), f d.symm =
      ∑ d ∈ univ.filter (fun d : G.Dart ↦ d.snd = v), f d := by
  refine sum_bij' (fun d _ => d.symm) (fun d _ => d.symm) ?_ ?_ ?_ ?_ ?_ <;> simp
end SixFlow.Tutte
