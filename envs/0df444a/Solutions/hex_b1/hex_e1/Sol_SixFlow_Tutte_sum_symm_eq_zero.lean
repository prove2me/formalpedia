-- Prove2me | solution 1 for SixFlow.Tutte.sum_symm_eq_zero
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T21:54:05.446283+00:00
-- url     : https://prove2.me/submissions/7b290872-0995-403f-b949-7cbf3a2612a3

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
theorem _root_.solution (ψ : G.Dart → ℤ) (ha : ∀ d, ψ d.symm = -ψ d) : ∑ d, ψ d = 0 := by
  have h : ∑ d, ψ d = ∑ d : G.Dart, ψ d.symm :=
    (Fintype.sum_equiv (Dart.symm_involutive.toPerm _) (fun d : G.Dart => ψ d.symm) ψ
      (fun _ => rfl)).symm
  simp only [ha, sum_neg_distrib] at h
  linarith
end SixFlow.Tutte
