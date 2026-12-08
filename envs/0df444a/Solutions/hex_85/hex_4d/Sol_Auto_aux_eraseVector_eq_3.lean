-- Prove2me | solution 3 for Auto.aux_eraseVector_eq
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T15:06:56.246627+00:00
-- url     : https://prove2.me/submissions/a0b6602e-3419-4889-a35c-c01c27f617c6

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
theorem solution (d : ℕ) (i : Fin (d + 2))
    (x : RealVector (d + 2)) :
    aux_eraseVector (d + 2) (by omega) i x = eraseVector i x := by
  try intros
  first
  | rfl
  | omega
  | ring
  | norm_num
  | decide
  | simp
  | simp_all
  | (norm_cast; first | omega | ring | simp_all)
  | (simp_all; first | omega | ring | norm_num)
  | (ext; simp_all)
  | grind
  | aesop
  | (try unfold aux_eraseVector; try unfold omega; try unfold eraseVector; first | rfl | omega | ring | norm_num | simp_all | grind)
