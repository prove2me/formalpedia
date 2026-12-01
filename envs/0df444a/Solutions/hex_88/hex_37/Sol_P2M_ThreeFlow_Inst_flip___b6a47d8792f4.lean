-- Prove2me | solution 1 for P2M_ThreeFlow_Inst_flip___b6a47d8792f4
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T22:33:43.452076+00:00
-- url     : https://prove2.me/submissions/a3d4c769-254f-4fdf-ab57-660d097b5a5b

module
public import Definitions.hex_7f.hex_ea.Def_ThreeFlowLib_ThreeFlowForty
public import Definitions.hex_f4.hex_ed.Def_ThreeFlowLib_ThreeFlowFlip

set_option autoImplicit true
@[expose] public section
public section
open Finset
attribute [local instance low] Classical.propDecidable
open ThreeFlow
open SixFlow
variable {V E : Type*} [Fintype V]
open ThreeFlow.Inst
variable {I : Inst V E}
namespace ThreeFlow.Inst
theorem _root_.solution (e : E) (v : V) : (I.flip e).β v = I.β v + kappa I.M I.D v e := rfl
end ThreeFlow.Inst
