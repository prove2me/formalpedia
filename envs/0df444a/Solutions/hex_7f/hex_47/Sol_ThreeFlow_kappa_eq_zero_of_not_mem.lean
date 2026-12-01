-- Prove2me | solution 1 for ThreeFlow.kappa_eq_zero_of_not_mem
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T22:08:24.084873+00:00
-- url     : https://prove2.me/submissions/e1b1e11a-7ff8-429d-9f83-9547d114e67b

module
public import Definitions.hex_5d.hex_70.Def_ThreeFlowLib_ThreeFlowCut
public import Definitions.hex_f9.hex_c9.Def_ThreeFlowLib_ThreeFlowDelete

set_option autoImplicit true
@[expose] public section
public section
open Finset
attribute [local instance low] Classical.propDecidable
open ThreeFlow
open SixFlow
variable {V E : Type*} [Fintype V]
namespace ThreeFlow
theorem _root_.solution {M : MG V E} {S : Finset V}
    (hS : ∀ e ∈ M.act, M.src e ∈ S ∧ M.tgt e ∈ S) {g : E → ZMod 3} {v : V} (hv : v ∉ S)
    (e : E) : kappa M g v e = 0 := by
  unfold kappa
  split_ifs with h0 h1 h2 h2
  · exact absurd (h1 ▸ (hS e h0).2) hv
  · exact absurd (h1 ▸ (hS e h0).2) hv
  · exact absurd (h2 ▸ (hS e h0).1) hv
  · simp
  · rfl
end ThreeFlow
