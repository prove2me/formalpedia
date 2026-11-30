-- Prove2me | solution 1 for Auto.aux_succAbove_nonlast_comm
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T16:49:07.487626+00:00
-- url     : https://prove2.me/submissions/0a139765-32d7-434e-b67c-dd12f5ed4213

module
public import Definitions.hex_0b.hex_0d.Def_LeanNct_Auto_Preliminaries_KKernels
public import Definitions.hex_f7.hex_10.Def_LeanNct_Auto_Preliminaries_MKernels

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory
open scoped BigOperators ENNReal
noncomputable section
namespace Auto
theorem _root_.solution (d : ℕ) (i : Fin (d + 2))
    (hi : i ≠ Fin.last (d + 1)) (a : Fin (d + 1)) (ha : a ≠ Fin.last d) :
    i.succAbove a =
      ((aux_nonlastIndex (d + 1) i hi).succAbove
        (aux_nonlastIndex d a ha)).castSucc := by
  have hi_eq : aux_nonlastIndex (d + 1) i hi = i.castPred hi := Fin.ext rfl
  have ha_eq : aux_nonlastIndex d a ha = a.castPred ha := Fin.ext rfl
  rw [hi_eq, ha_eq]
  exact (congrArg Fin.castSucc (Fin.castPred_succAbove_castPred hi ha)).symm
end Auto
