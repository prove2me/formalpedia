-- Prove2me | solution 1 for Auto.aux_caseOneExactSlotOf_eq_caseOneExactSlotOf
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:20:18.142079+00:00
-- url     : https://prove2.me/submissions/12c9a818-cf70-4d6c-888a-10c237e36658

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
namespace Auto
theorem _root_.solution
    (lam : ℤ → ℝ) (q : SequencePair × Fin 2) (r : Fin 5) :
    aux_caseOneExactSlotOf lam q r = caseOneExactSlotOf lam q r := by
  unfold aux_caseOneExactSlotOf caseOneExactSlotOf
  unfold aux_caseOneExactM1Scale caseOneExactM1Scale
  rfl
end Auto
