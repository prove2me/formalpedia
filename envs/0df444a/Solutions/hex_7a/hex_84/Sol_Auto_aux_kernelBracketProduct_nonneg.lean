-- Prove2me | solution 1 for Auto.aux_kernelBracketProduct_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T05:10:08.573351+00:00
-- url     : https://prove2.me/submissions/4138548e-a21a-454e-855d-473fac593858

module
public import Definitions.hex_ca.hex_dc.Def_LeanNct_Auto_MainArgument_MultipliersHLN
public import Definitions.hex_86.hex_94.Def_LeanNct_Auto_Preliminaries_ConvolutionAlongVector
public import Definitions.hex_eb.hex_83.Def_LeanNct_Auto_MainArgument_GaussianDomination
public import Theorems.hex_22.hex_05.Thm_Auto_aux_scaledBracketBump_nonneg


set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory
open scoped BigOperators ENNReal Real FourierTransform
noncomputable section
namespace Auto
theorem _root_.solution (q : SequencePair × Fin 2)
    (hq : ∀ r : Fin 2, SpacedSequence (q.1 r)) (j : ℤ) (v : RealPlane) :
    0 ≤ aux_kernelBracketProduct q j v := by
  unfold aux_kernelBracketProduct
  exact mul_nonneg
    (aux_scaledBracketBump_nonneg 2 ((hq 0 j).1) _)
    (aux_scaledBracketBump_nonneg 2 ((hq 1 j).1) _)
end Auto
