-- Prove2me | solution 1 for GlobalTheory.T.line_chern_product_sum
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T17:27:26.709291+00:00
-- url     : https://prove2.me/submissions/e1a52813-bc77-4d00-94ed-d5c13716ffe0

import Mathlib
import Definitions.hex_c7.hex_db.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LineChernProductSum
import Mathlib
import Definitions.hex_b9.hex_f9.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_HodgeFrameGram
import Definitions.hex_cc.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LineChernProductSumStatement
import Theorems.hex_45.hex_39.Thm_GlobalTheory_ChernProd_lineChern_prod


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Complex ComplexConjugate GlobalTheory.HermFrame GlobalTheory.IndefiniteRowSideFullHecke.HodgeFrameGram
open scoped ComplexOrder ContDiff
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E]
    (T : Type) [Fintype T] (f : T → E → ℝ) (y : E),
    (∀ τ, ContDiffAt ℝ 2 (f τ) y) → (∀ τ, 0 < f τ y) → ∀ ξ η,
      lineChern (fun x => ∏ τ, f τ x) y ξ η = ∑ τ, lineChern (f τ) y ξ η := by
  first | exact @GlobalTheory.ChernProd.lineChern_prod | exact GlobalTheory.ChernProd.lineChern_prod | (intros; apply GlobalTheory.ChernProd.lineChern_prod <;> assumption)
end _root_.GlobalTheory.T
