-- Prove2me | solution 1 for ThreeFlow.Inst.Pre.good
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T22:01:51.974543+00:00
-- url     : https://prove2.me/submissions/b161acd3-9e76-49bf-9907-f4c5bb4331dd

module
public import Definitions.hex_a1.hex_45.Def_ThreeFlowLib_ThreeFlowDefs
public import Definitions.hex_cb.hex_e2.Def_ThreeFlowLib_ThreeFlowInst

set_option autoImplicit true
@[expose] public section
public section
open Finset
attribute [local instance low] Classical.propDecidable
open ThreeFlow
open SixFlow
open ThreeFlow.Inst
variable {V E : Type*} [Fintype V]
namespace ThreeFlow.Inst
namespace Pre
theorem _root_.solution {I : Inst V E} (h : I.Pre) (hroot : RootOK (I.d {I.z}) (I.β I.z))
    (hcuts : ∀ A ⊆ I.W, A.Nonempty → A ≠ I.W → CutOK (I.d A) (I.bs A)) : I.Good :=
  ⟨h.z_mem, h.ends, h.β_out, h.sum_β, h.D_ne, h.D_bd, hroot, hcuts⟩
end Pre
end ThreeFlow.Inst
