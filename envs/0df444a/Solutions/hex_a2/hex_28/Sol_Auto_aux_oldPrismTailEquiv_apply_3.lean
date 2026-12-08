-- Prove2me | solution 3 for Auto.aux_oldPrismTailEquiv_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T14:09:41.225344+00:00
-- url     : https://prove2.me/submissions/c6c3163b-031a-4ed2-87e9-f886a8550c72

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
theorem solution (k d : ℕ) (x : RealVector (d + 1)) :
    aux_oldPrismTailEquiv k d x = aux_oldPrismTail k d x := by
  try intros
  first
  | rfl
  | simp
  | simp_all
  | (ext; simp_all)
  | ring
  | omega
  | norm_num
  | decide
  | grind
  | aesop
  | (try unfold aux_oldPrismTailEquiv; try unfold aux_oldPrismTail; first | rfl | simp_all | ring | omega | grind | aesop)
