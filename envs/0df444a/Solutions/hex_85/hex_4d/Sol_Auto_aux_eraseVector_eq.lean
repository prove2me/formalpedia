-- Prove2me | solution 1 for Auto.aux_eraseVector_eq
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T16:50:07.483458+00:00
-- url     : https://prove2.me/submissions/b5d9034f-4825-4847-8eba-44c11faf5ebc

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
    (x : RealVector (d + 2)) :
    aux_eraseVector (d + 2) (by omega) i x = eraseVector i x := by
  funext a
  simp [aux_eraseVector, eraseVector]
end Auto
