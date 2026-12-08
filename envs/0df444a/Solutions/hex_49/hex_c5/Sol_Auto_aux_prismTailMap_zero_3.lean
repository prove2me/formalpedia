-- Prove2me | solution 3 for Auto.aux_prismTailMap_zero
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T09:47:11.892888+00:00
-- url     : https://prove2.me/submissions/fdb75aed-c9db-4839-861a-2ee9660e40d7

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
theorem solution {k d : ℕ} (s : ℝ) (a : RealVector k)
    (t : RealVector d) :
    aux_prismTailMap (0 : Fin (d + 1)) s a t = t := by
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
