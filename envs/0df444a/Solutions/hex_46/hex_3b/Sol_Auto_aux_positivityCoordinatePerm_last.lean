-- Prove2me | solution 1 for Auto.aux_positivityCoordinatePerm_last
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T18:13:09.235867+00:00
-- url     : https://prove2.me/submissions/57b369e2-aca3-4968-8f86-a15fa64a7d49

module
public import Definitions.hex_ad.hex_26.Def_LeanNct_Auto_WienerSpace
public import Definitions.hex_0b.hex_0d.Def_LeanNct_Auto_Preliminaries_KKernels
public import Theorems.hex_cf.hex_b7.Thm_Auto_aux_positivityIndexPerm_apply_self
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
    aux_positivityCoordinatePerm k i x (Fin.last k) = x i := by
  rw [← aux_positivityIndexPerm_apply_self]
  exact aux_positivityCoordinatePerm_apply_index k i x i
end Auto
