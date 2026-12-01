-- Prove2me | solution 1 for ThreeFlow.ebtw_comm
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T22:03:39.283935+00:00
-- url     : https://prove2.me/submissions/77bf4f17-b0e3-4ec6-aaf2-a2d7b2075810

module
public import Definitions.hex_cb.hex_e2.Def_ThreeFlowLib_ThreeFlowInst
public import Definitions.hex_5d.hex_70.Def_ThreeFlowLib_ThreeFlowCut

set_option autoImplicit true
@[expose] public section
public section
open Finset
attribute [local instance low] Classical.propDecidable
open ThreeFlow
open SixFlow
variable {V E : Type*} [Fintype V]
namespace ThreeFlow
theorem _root_.solution (M : MG V E) (X Y : Finset V) : ebtw M X Y = ebtw M Y X := by
  unfold ebtw
  congr 1
  ext e
  simp only [mem_filter]
  tauto
end ThreeFlow
