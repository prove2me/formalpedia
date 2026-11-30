-- Prove2me | solution 1 for Auto.aux_caseOneExactSlotTerm_eq_caseOneSlotProduct
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:21:37.920534+00:00
-- url     : https://prove2.me/submissions/0a9ea149-cf3b-4f2b-bcf7-a4dbe66c0c69

module
public import Definitions.hex_ca.hex_dc.Def_LeanNct_Auto_MainArgument_MultipliersHLN
public import Definitions.hex_86.hex_94.Def_LeanNct_Auto_Preliminaries_ConvolutionAlongVector
public import Definitions.hex_eb.hex_83.Def_LeanNct_Auto_MainArgument_GaussianDomination
public import Theorems.hex_74.hex_ab.Thm_Auto_aux_caseOneExactSlotOf_eq_caseOneExactSlotOf

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory
open scoped BigOperators ENNReal Real FourierTransform
noncomputable section
namespace Auto
theorem _root_.solution
    (lam : ℤ → ℝ) (q : SequencePair × Fin 2) (j : ℤ) (v : RealPlane) (r : Fin 5) :
    aux_caseOneExactSlotTerm lam q j v r =
      aux_caseOneSlotProduct j v (caseOneExactSlotOf lam q r) := by
  simp only [aux_caseOneExactSlotTerm, aux_caseOneSlotProduct,
    aux_caseOneExactSlotOf_eq_caseOneExactSlotOf]
end Auto
