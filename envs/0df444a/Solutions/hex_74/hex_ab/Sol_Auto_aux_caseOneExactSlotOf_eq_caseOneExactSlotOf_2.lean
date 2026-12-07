-- Prove2me | solution 2 for Auto.aux_caseOneExactSlotOf_eq_caseOneExactSlotOf
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T13:29:39.833486+00:00
-- url     : https://prove2.me/submissions/16dba0a3-b1b4-441c-8c3f-345ee7f460b9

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
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
