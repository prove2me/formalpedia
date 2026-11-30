-- Prove2me | solution 1 for OlevskiiGram.gramMatrix_psd_le_one
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T10:50:07.793173+00:00
-- url     : https://prove2.me/submissions/8947cdd2-d9e2-4246-ac97-15eb43f9ca35

import Definitions.hex_1a.hex_02.Def_Lean_Code_RealConvex
import Mathlib.Analysis.InnerProductSpace.GramMatrix
import Definitions.hex_df.hex_83.Def_Lean_Code_ComplexReduction
import Theorems.hex_36.hex_57.Thm_OlevskiiGram_complexPSD_of_posSemidef
import Theorems.hex_35.hex_90.Thm_OlevskiiGram_complexPSD_one_sub_of_operatorNorm

set_option autoImplicit true
noncomputable section
open scoped BigOperators ComplexConjugate ComplexOrder
open OlevskiiGram
namespace OlevskiiGram
theorem _root_.solution
    {N : ℕ} {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (z : Fin N → H) :
    matrixL2OperatorNormLE (gramMatrix z) 1 →
      ComplexHermitian (gramMatrix z) ∧
      ComplexLoewnerBetweenZeroAndOne (gramMatrix z) := by
  intro hG
  constructor
  · intro i j
    simp [gramMatrix]
  · constructor
    · have hgram : gramMatrix z = (Matrix.gram ℂ z).transpose := by
        ext i j
        simp [gramMatrix, Matrix.gram]
      have hpos : (gramMatrix z).PosSemidef := by
        rw [hgram]
        exact (Matrix.posSemidef_gram ℂ z).transpose
      exact complexPSD_of_posSemidef _ hpos
    · exact complexPSD_one_sub_of_operatorNorm (gramMatrix z) hG
end OlevskiiGram
