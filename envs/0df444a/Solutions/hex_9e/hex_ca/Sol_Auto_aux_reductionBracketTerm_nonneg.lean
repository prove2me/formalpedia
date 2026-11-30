-- Prove2me | solution 1 for Auto.aux_reductionBracketTerm_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T00:47:56.655765+00:00
-- url     : https://prove2.me/submissions/1b65805c-35c7-4c25-b168-c0cfcba4d5f4

module
public import Definitions.hex_0e.hex_bb.Def_LeanNct_Auto_MainArgument_MainInduction
public import Definitions.hex_29.hex_ec.Def_LeanNct_Auto_Reduction_OnDiagonalMainArgument
public import Theorems.hex_d6.hex_d1.Thm_Auto_aux_reductionBracketScales_spaced
public import Theorems.hex_4c.hex_88.Thm_Auto_aux_scaledBracketBumpReal_nonneg
public import Theorems.hex_ba.hex_4c.Thm_Auto_aux_spacedSequence_pos


set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Set
open scoped BigOperators ENNReal FourierTransform Real
noncomputable section
namespace Auto
theorem _root_.solution (D : ReductionData) (h : ℕ)
    (b : ReductionScaleTriple D.a × Fin 8) (j : ℤ) (v : RealPlane) :
    0 ≤ aux_reductionBracketTerm D h b j v := by
  unfold aux_reductionBracketTerm
  apply mul_nonneg
  · exact aux_scaledBracketBumpReal_nonneg _ _ _
      (aux_spacedSequence_pos (aux_reductionBracketScales_spaced D h b 0) j)
  · exact aux_scaledBracketBumpReal_nonneg _ _ _
      (aux_spacedSequence_pos (aux_reductionBracketScales_spaced D h b 1) j)
end Auto
