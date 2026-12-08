-- Prove2me | solution 3 for Auto.aux_nonlastIndex_castSucc
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T15:57:12.042431+00:00
-- url     : https://prove2.me/submissions/c9f31d65-2ffe-459e-a8f8-b3f99cc7945b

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
  | (try unfold aux_nonlastIndex; try unfold castSucc; first | rfl | omega | ring | norm_num | simp_all | grind)
