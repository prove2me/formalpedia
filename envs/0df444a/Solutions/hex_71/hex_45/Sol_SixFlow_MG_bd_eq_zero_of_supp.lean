-- Prove2me | solution 1 for SixFlow.MG.bd_eq_zero_of_supp
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T22:00:09.541142+00:00
-- url     : https://prove2.me/submissions/f3904a25-02c1-46e6-b287-8a39c01c18a3

module
public import Mathlib
public import Definitions.hex_86.hex_00.Def_ThreeFlowLib_SixFlowMG
public import Theorems.hex_87.hex_21.Thm_SixFlow_MG_mem_ins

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
theorem _root_.solution {f : E → A} {T : Finset V} (hf : ∀ e, e ∉ M.ins T → f e = 0)
    {v : V} (hv : v ∉ T) : M.bd f v = 0 := by
  refine sum_eq_zero fun e he => ?_
  by_cases hin : e ∈ M.ins T
  · rw [mem_ins] at hin
    have h1 : M.tgt e ≠ v := fun h => hv (h ▸ hin.2.2)
    have h2 : M.src e ≠ v := fun h => hv (h ▸ hin.2.1)
    simp [h1, h2]
  · simp [hf e hin]
end SixFlow.MG
