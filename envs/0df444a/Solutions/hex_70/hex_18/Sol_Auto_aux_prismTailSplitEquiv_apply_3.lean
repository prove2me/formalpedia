-- Prove2me | solution 3 for Auto.aux_prismTailSplitEquiv_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T10:07:49.923334+00:00
-- url     : https://prove2.me/submissions/c99934fb-8585-4d63-9b44-9a0c00164105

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
theorem solution (d : ℕ) (j : Fin (d + 1))
    (t : RealVector (d + 1)) :
    aux_prismTailSplitEquiv d j t = (t j, eraseVector j t) := by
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
  | (try unfold aux_prismTailSplitEquiv; try unfold eraseVector; first | rfl | simp_all | ring | omega | grind | aesop)
