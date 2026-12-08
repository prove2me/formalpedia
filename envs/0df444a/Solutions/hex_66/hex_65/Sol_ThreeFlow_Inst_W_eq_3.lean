-- Prove2me | solution 3 for ThreeFlow.Inst.W_eq
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T13:46:17.548314+00:00
-- url     : https://prove2.me/submissions/88b37e89-2c11-48e9-8805-70e6bbf334e6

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
open ThreeFlow.Inst
theorem solution (I : Inst V E) : I.W = I.S.erase I.z := by
  try intros
  first
  | rfl
  | ring
  | abel
  | norm_num
  | simp
  | simp_all
  | (simp_all; first | ring | abel | norm_num)
  | (field_simp; first | ring | simp_all)
  | (ext; simp_all)
  | grind
  | aesop
  | (try unfold I.W; try unfold I.S.erase; try unfold I.z; first | rfl | ring | abel | norm_num | simp_all | grind)
