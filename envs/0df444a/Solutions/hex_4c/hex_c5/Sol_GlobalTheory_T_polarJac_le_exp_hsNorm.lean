-- Prove2me | solution 1 for GlobalTheory.T.polarJac_le_exp_hsNorm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T05:06:13.824323+00:00
-- url     : https://prove2.me/submissions/310cce84-66e1-41a3-8c2b-4c959ed2c353

import Mathlib
import Definitions.hex_c7.hex_49.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PolarJacLeExp
import Definitions.hex_55.hex_7e.Def_Formalism_SharpRestriction_Divisibility_SchurIrreducible
import Definitions.hex_14.hex_86.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsFockIPOfFockData
import Definitions.hex_93.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PolarJacLeExpStatement
import Theorems.hex_8d.hex_69.Thm_GlobalTheory_PolarJacBound_polarJac_le_exp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions.TH Formalism.MainNotions.SchurIrreducible GlobalTheory.FockAlg MvPolynomial
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (p q : ℕ) (h : ℕ → ℝ), (∏ i ∈ Finset.range (min p q), shc (2 * h i) * shc (h i) ^ (2 * (max p q - min p q))) * (∏ i ∈ Finset.range (min p q), ∏ j ∈ Finset.range (min p q), if i < j then (shc (h i - h j) * shc (h i + h j)) ^ 2 else 1) ≤ Real.exp (((p + q : ℕ) : ℝ) * Real.sqrt (2 * (min p q : ℕ)) * hsNorm (aOf p q h)) := by
  first | exact @GlobalTheory.PolarJacBound.polarJac_le_exp | exact GlobalTheory.PolarJacBound.polarJac_le_exp | (intros; apply GlobalTheory.PolarJacBound.polarJac_le_exp <;> assumption)
end _root_.GlobalTheory.T
