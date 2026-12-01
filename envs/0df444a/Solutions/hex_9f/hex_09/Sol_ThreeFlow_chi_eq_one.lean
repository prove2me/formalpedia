-- Prove2me | solution 1 for ThreeFlow.chi_eq_one
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T22:07:36.88416+00:00
-- url     : https://prove2.me/submissions/ac6afe2e-8cb6-4e33-a0cd-f39e88327ec1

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
theorem _root_.solution {M : MG V E} {A : Finset V} {e : E} (h : Crosses M A e) : chi M A e = 1 := by
  simp [chi, h]
end ThreeFlow
