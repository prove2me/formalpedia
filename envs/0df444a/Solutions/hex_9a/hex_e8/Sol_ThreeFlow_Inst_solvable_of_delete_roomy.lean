-- Prove2me | solution 1 for ThreeFlow.Inst.solvable_of_delete_roomy
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T22:12:30.476023+00:00
-- url     : https://prove2.me/submissions/1e1131a4-b181-442b-8145-79ee29c707b2

module
public import Definitions.hex_5d.hex_70.Def_ThreeFlowLib_ThreeFlowCut
public import Definitions.hex_f9.hex_c9.Def_ThreeFlowLib_ThreeFlowDelete
public import Theorems.hex_bf.hex_36.Thm_ThreeFlow_Inst_delete_good
public import Theorems.hex_dc.hex_92.Thm_ThreeFlow_Inst_delete_measure
public import Theorems.hex_9e.hex_af.Thm_ThreeFlow_Inst_solvable_of_delete
public import Theorems.hex_54.hex_71.Thm_ThreeFlow_Inst_delete_cuts_of_roomy

set_option autoImplicit true
@[expose] public section
public section
open Finset
attribute [local instance low] Classical.propDecidable
open ThreeFlow
open SixFlow
variable {V E : Type*} [Fintype V]
open ThreeFlow.Inst
namespace ThreeFlow.Inst
theorem _root_.solution {I : Inst V E} (ih : I.IH) (hI : I.Good) (hR : I.NoTight)
    {e : E} (he : e ∈ I.M.act) {s : ZMod 3} (hs : s ≠ 0) (hsD : e ∈ I.M.cut {I.z} → s = I.D e)
    (hsing : ∀ u ∈ I.W, Crosses I.M {u} e →
      CutOK (I.d {u} - 1) (I.β u - kappa I.M (fun _ => s) u e)) : I.Solvable :=
  solvable_of_delete hs hsD (ih _ (delete_good hI hs hsD (delete_cuts_of_roomy hI hR hs hsing))
    (delete_measure hI he s))
end ThreeFlow.Inst
