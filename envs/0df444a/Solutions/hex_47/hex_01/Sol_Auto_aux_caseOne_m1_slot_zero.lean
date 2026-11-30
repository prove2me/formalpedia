-- Prove2me | solution 1 for Auto.aux_caseOne_m1_slot_zero
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:19:56.647885+00:00
-- url     : https://prove2.me/submissions/b7a054d3-76c5-4fc9-a094-dc10bebe9dbe

module
public import Definitions.hex_ca.hex_dc.Def_LeanNct_Auto_MainArgument_MultipliersHLN
public import Definitions.hex_86.hex_94.Def_LeanNct_Auto_Preliminaries_ConvolutionAlongVector
public import Definitions.hex_eb.hex_83.Def_LeanNct_Auto_MainArgument_GaussianDomination
public import Theorems.hex_46.hex_44.Thm_Auto_aux_caseOne_Wone

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory
open scoped BigOperators ENNReal Real FourierTransform
noncomputable section
namespace Auto
theorem _root_.solution
    (lam : ℤ → ℝ) (q : SequencePair × Fin 2) (j : ℤ) (w₀ w₁ : ℝ)
    (hqu : q.2 = 1) :
    scaledBracketBumpReal (3 / 2 : ℝ) (Real.sqrt 2 * lam j) (Real.sqrt 2 * w₀) *
        scaledBracketBumpReal (3 / 2 : ℝ) (q.1 1 j) (Real.sqrt 2 * w₁) =
      aux_caseOneExactSlotTerm lam q j (w₀ - w₁, w₀ + w₁) 0 := by
  simp [aux_caseOneExactSlotTerm, aux_caseOneExactSlotOf,
    aux_caseOneExactM1Scale, hqu, aux_sequencePairOf, aux_caseOne_Wone]
end Auto
