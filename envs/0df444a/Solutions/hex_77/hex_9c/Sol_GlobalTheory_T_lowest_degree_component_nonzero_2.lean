-- Prove2me | solution 2 for GlobalTheory.T.lowest_degree_component_nonzero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T19:26:46.267488+00:00
-- url     : https://prove2.me/submissions/b7c52983-f340-4b2d-b5ed-0728c1906c90

import Mathlib
import Definitions.hex_5e.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LowestDegreeComponentNonzero
import Mathlib
import Definitions.hex_10.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TprodMemTensSpan
import Definitions.hex_15.hex_95.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LowestDegreeComponentNonzeroStatement
import Theorems.hex_f6.hex_83.Thm_GlobalTheory_AutMult_IsTensorMap_apply
import Theorems.hex_c3.hex_1f.Thm_GlobalTheory_KFixIrr_lowOne_minors_ne_bot


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (P Q R S : ℕ) (x : ℚ) (k k' : ℕ), P ≤ R → Q ≤ S → 0 < k → 0 < k' → x - Formalism.BasicNotions.TH.cPair R S = k → x + Formalism.BasicNotions.TH.cPair R S = k' → GlobalTheory.KFixIrr.lowOne P Q R S x (P * k + Q * k') ≠ ⊥ := by
  first | exact @GlobalTheory.KFixIrr.lowOne_minors_ne_bot | exact GlobalTheory.KFixIrr.lowOne_minors_ne_bot | (intros; apply GlobalTheory.KFixIrr.lowOne_minors_ne_bot <;> assumption)
end _root_.GlobalTheory.T
