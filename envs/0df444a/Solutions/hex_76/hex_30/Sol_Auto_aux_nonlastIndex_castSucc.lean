-- Prove2me | solution 1 for Auto.aux_nonlastIndex_castSucc
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T16:42:46.825532+00:00
-- url     : https://prove2.me/submissions/7d07b3cc-425a-45db-aaf7-ca002add6f0a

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
theorem _root_.solution (n : ℕ) (i : Fin (n + 1)) (hi : i ≠ Fin.last n) :
    (aux_nonlastIndex n i hi).castSucc = i := by
  apply Fin.ext
  rfl
end Auto
