-- Prove2me | solution 2 for Auto.aux_nonlastIndex_castSucc
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T13:21:55.332634+00:00
-- url     : https://prove2.me/submissions/c277ae7a-3293-4b16-989c-37e9d3e8ce0d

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
theorem solution (n : ℕ) (i : Fin (n + 1)) (hi : i ≠ Fin.last n) :
    (aux_nonlastIndex n i hi).castSucc = i := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
