-- Prove2me | solution 1 for ThreeFlow.kappa_ne_zero_of_crosses
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T22:09:44.59854+00:00
-- url     : https://prove2.me/submissions/d328eb09-7de0-41da-9653-9cace809d272

module
public import Definitions.hex_5d.hex_70.Def_ThreeFlowLib_ThreeFlowCut
public import Definitions.hex_f9.hex_c9.Def_ThreeFlowLib_ThreeFlowDelete
public import Theorems.hex_00.hex_a1.Thm_ThreeFlow_sum_kappa_of_crosses

set_option autoImplicit true
@[expose] public section
public section
open Finset
attribute [local instance low] Classical.propDecidable
open ThreeFlow
open SixFlow
variable {V E : Type*} [Fintype V]
namespace ThreeFlow
theorem _root_.solution {M : MG V E} {A : Finset V} {e : E} (h : Crosses M A e)
    {g : E → ZMod 3} (hg : g e ≠ 0) : ∑ v ∈ A, kappa M g v e ≠ 0 := by
  rcases sum_kappa_of_crosses h g with h' | h' <;> rw [h'] <;> simpa using hg
end ThreeFlow
