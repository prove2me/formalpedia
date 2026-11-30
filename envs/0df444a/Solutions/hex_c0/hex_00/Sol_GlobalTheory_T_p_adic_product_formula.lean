-- Prove2me | solution 1 for GlobalTheory.T.p_adic_product_formula
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T17:13:00.982036+00:00
-- url     : https://prove2.me/submissions/5892305f-40d7-4118-990a-1080790eac19

import Mathlib
import Definitions.hex_7e.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PAdicProductFormula
import Mathlib
import Definitions.hex_61.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PAdicProductFormulaStatement
import Theorems.hex_1d.hex_52.Thm_GlobalTheory_sum_log_norm_embeddings_padicComplex


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (K : Type) [Field K] [NumberField K] (p : ℕ) [Fact p.Prime] (a : K), a ≠ 0 → ∑ᶠ j : K →+* ℂ_[p], Real.log ‖j a‖ = -((padicValRat p (Algebra.norm ℚ a) : ℝ) * Real.log p) := by
  first | exact @GlobalTheory.sum_log_norm_embeddings_padicComplex | exact GlobalTheory.sum_log_norm_embeddings_padicComplex | (intros; apply GlobalTheory.sum_log_norm_embeddings_padicComplex <;> assumption)
end _root_.GlobalTheory.T
