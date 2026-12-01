-- Prove2me | solution 1 for ThreeFlow.Inst.not_inside_of_cut_compl
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T22:16:08.610847+00:00
-- url     : https://prove2.me/submissions/94754059-0098-4c77-a8c9-0b49961176fe

module
public import Definitions.hex_41.hex_1e.Def_ThreeFlowLib_ThreeFlowSplit
public import Definitions.hex_81.hex_90.Def_ThreeFlowLib_ThreeFlowTight
public import Theorems.hex_fb.hex_83.Thm_SixFlow_MG_mem_cut


set_option autoImplicit true
@[expose] public section
public section
open Finset
attribute [local instance low] Classical.propDecidable
open ThreeFlow
open SixFlow
variable {V E : Type*} [Fintype V]
open ThreeFlow.Inst
variable {I : Inst V E} {A : Finset V} {g : E → ZMod 3}
namespace ThreeFlow.Inst
theorem _root_.solution {e : E} (he : e ∈ I.M.cut (I.S \ A)) : ¬ Inside I.M A e := by
  rintro ⟨h1, h2⟩
  rw [MG.mem_cut] at he
  rcases he.2 with ⟨h3, -⟩ | ⟨-, h3⟩
  · exact (mem_sdiff.mp h3).2 h1
  · exact (mem_sdiff.mp h3).2 h2
end ThreeFlow.Inst
