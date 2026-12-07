-- Prove2me | solution 2 for Auto.aux_eraseVector_eq
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T13:29:22.378847+00:00
-- url     : https://prove2.me/submissions/fa34b87f-ee94-4202-bb7a-fb86c4d3072d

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
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
