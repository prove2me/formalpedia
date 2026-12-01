-- Prove2me | solution 1 for ThreeFlow.PairData.kappa_lift_b
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T22:23:18.888027+00:00
-- url     : https://prove2.me/submissions/bc0af0f8-062b-4308-8761-79f74ed2f05c

module
public import Definitions.hex_a5.hex_5c.Def_ThreeFlowLib_ThreeFlowMove
public import Definitions.hex_69.hex_a0.Def_ThreeFlowLib_ThreeFlowLift
public import Theorems.hex_b5.hex_5d.Thm_ThreeFlow_Ends_symm
public import Theorems.hex_70.hex_38.Thm_ThreeFlow_Inst_contrRoot_z
public import Theorems.hex_cb.hex_a4.Thm_ThreeFlow_Inst_contrW_z
attribute [local simp] ThreeFlow.Inst.contrRoot_z
attribute [local simp] ThreeFlow.Inst.contrW_z



set_option autoImplicit true
@[expose] public section
public section
open Finset
attribute [local instance low] Classical.propDecidable
open ThreeFlow
open SixFlow
variable {V E : Type*} [Fintype V]
variable {M : MG V E} {u a b : V} {p q : E}
namespace ThreeFlow
namespace PairData
theorem _root_.solution (h : PairData M u p q a b) (g : E → ZMod 3) :
    kappa (liftPair M u p q b) g b p = kappa M g u p := by
  have ha : p ∈ (liftPair M u p q b).act := mem_erase.mpr ⟨h.hpq, h.hp.1⟩
  rcases h.hp.2 with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
    simp [kappa, liftPair, ha, h.hp.1, h1, h2, h.hpq, h.hua, h.hub, h.hab, h.hua.symm, h.hub.symm,
      h.hab.symm]
end PairData
end ThreeFlow
