-- Prove2me | solution 3 for Auto.aux_caseOneExactSlotOf_eq_caseOneExactSlotOf
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T15:08:28.803704+00:00
-- url     : https://prove2.me/submissions/a9a4d102-3bff-459f-9bce-09cc7a07823e

module
public import Definitions.hex_ca.hex_dc.Def_LeanNct_Auto_MainArgument_MultipliersHLN
public import Definitions.hex_86.hex_94.Def_LeanNct_Auto_Preliminaries_ConvolutionAlongVector
public import Definitions.hex_eb.hex_83.Def_LeanNct_Auto_MainArgument_GaussianDomination
set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory
open scoped BigOperators ENNReal Real FourierTransform
noncomputable section
theorem solution
    (lam : ℤ → ℝ) (q : SequencePair × Fin 2) (r : Fin 5) :
    aux_caseOneExactSlotOf lam q r = caseOneExactSlotOf lam q r := by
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
  | (try unfold aux_caseOneExactSlotOf; try unfold lam; try unfold caseOneExactSlotOf; first | rfl | omega | ring | norm_num | simp_all | grind)
