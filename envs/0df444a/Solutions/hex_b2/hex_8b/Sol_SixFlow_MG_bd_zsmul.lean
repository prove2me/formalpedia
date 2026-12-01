-- Prove2me | solution 1 for SixFlow.MG.bd_zsmul
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T21:58:03.928153+00:00
-- url     : https://prove2.me/submissions/7c01b8cc-fd04-4f47-9e9c-1e413e75ada1

module
public import Mathlib
public import Definitions.hex_86.hex_00.Def_ThreeFlowLib_SixFlowMG

set_option autoImplicit true
@[expose] public section
public section
open Finset SimpleGraph
attribute [local instance low] Classical.propDecidable
open SixFlow
open SixFlow.MG
variable {V E : Type*} [Fintype V] {A : Type*} [AddCommGroup A] (M : MG V E)
variable {M}
namespace SixFlow.MG
theorem _root_.solution (h : E → ℤ) (c : A) (v : V) : M.bd (fun e => h e • c) v = M.bd h v • c := by
  simp only [bd, sum_smul, sub_smul, ite_smul, zero_smul]
end SixFlow.MG
