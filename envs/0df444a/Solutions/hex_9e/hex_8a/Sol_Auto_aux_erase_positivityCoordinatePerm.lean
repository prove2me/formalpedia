-- Prove2me | solution 1 for Auto.aux_erase_positivityCoordinatePerm
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T18:13:12.208732+00:00
-- url     : https://prove2.me/submissions/e1bc2c1c-7389-4146-9315-f0f7bff9ed6d

module
public import Definitions.hex_ad.hex_26.Def_LeanNct_Auto_WienerSpace
public import Definitions.hex_0b.hex_0d.Def_LeanNct_Auto_Preliminaries_KKernels
public import Theorems.hex_48.hex_ab.Thm_Auto_aux_positivityIndexPerm_apply_succAbove
public import Theorems.hex_5a.hex_1b.Thm_Auto_aux_positivityCoordinatePerm_apply_index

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
    (x : RealVector (k + 1)) :
    eraseVector (Fin.last k) (aux_positivityCoordinatePerm k i x) = eraseVector i x := by
  funext j
  rw [eraseVector, eraseVector]
  have hidx : aux_positivityIndexPerm k i (i.succAbove j) =
      (Fin.last k).succAbove j := by
    rw [aux_positivityIndexPerm_apply_succAbove]
    simp
  rw [← hidx]
  exact aux_positivityCoordinatePerm_apply_index k i x (i.succAbove j)
end Auto
