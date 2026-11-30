-- Prove2me | solution 1 for Auto.aux_positivityCubeEquiv_apply_index
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T18:12:46.728973+00:00
-- url     : https://prove2.me/submissions/92e66433-cea3-470d-a854-ab01cc508c57

module
public import Definitions.hex_ad.hex_26.Def_LeanNct_Auto_WienerSpace
public import Definitions.hex_0b.hex_0d.Def_LeanNct_Auto_Preliminaries_KKernels

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory
open Metric
open scoped BigOperators ENNReal
noncomputable section
namespace Auto
theorem _root_.solution (k : ℕ) (i : Fin (k + 1))
    (h : Fin (k + 1) → Fin 2) (j : Fin (k + 1)) :
    aux_positivityCubeEquiv k i h (aux_positivityIndexPerm k i j) = h j := by
  exact Equiv.piCongrLeft_apply_apply (fun _ : Fin (k + 1) => Fin 2)
    (aux_positivityIndexPerm k i) h j
end Auto
