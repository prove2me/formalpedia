-- Prove2me | solution 1 for Auto.aux_caseOneExactSlotTerm_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:12:28.808069+00:00
-- url     : https://prove2.me/submissions/f4adba5d-caca-41df-9ec4-e948f718f1ec

module
public import Definitions.hex_ca.hex_dc.Def_LeanNct_Auto_MainArgument_MultipliersHLN
public import Definitions.hex_86.hex_94.Def_LeanNct_Auto_Preliminaries_ConvolutionAlongVector
public import Definitions.hex_eb.hex_83.Def_LeanNct_Auto_MainArgument_GaussianDomination
public import Theorems.hex_63.hex_4e.Thm_Auto_aux_caseOneExactSlotOf_spaced
public import Theorems.hex_4c.hex_88.Thm_Auto_aux_scaledBracketBumpReal_nonneg


set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory
open scoped BigOperators ENNReal Real FourierTransform
noncomputable section
namespace Auto
theorem _root_.solution (lam : ℤ → ℝ) (hlam : SpacedSequence lam)
    (q : SequencePair × Fin 2) (hq : ∀ s : Fin 2, SpacedSequence (q.1 s))
    (j : ℤ) (v : RealPlane) (r : Fin 5) :
    0 ≤ aux_caseOneExactSlotTerm lam q j v r := by
  have hslot := aux_caseOneExactSlotOf_spaced lam hlam q hq r
  unfold aux_caseOneExactSlotTerm
  exact mul_nonneg
    (aux_scaledBracketBumpReal_nonneg _ _ _ ((hslot 0 j).1))
    (aux_scaledBracketBumpReal_nonneg _ _ _ ((hslot 1 j).1))
end Auto
