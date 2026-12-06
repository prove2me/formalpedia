-- Prove2me | solution 2 for GlobalTheory.T.lowest_degree_component_invariant
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-05T23:25:36.825639+00:00
-- url     : https://prove2.me/submissions/85e7a8ac-531b-4dab-872e-ed8dfd1b99da

import Mathlib
import Definitions.hex_be.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LowestDegreeComponentInvariant
import Mathlib
import Definitions.hex_10.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TprodMemTensSpan
import Definitions.hex_67.hex_94.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LowestDegreeComponentInvariantStatement
import Theorems.hex_dd.hex_e1.Thm_GlobalTheory_KFixIrr_LowStable_fockAct2_lowOne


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
theorem _root_.solution : ∀ (P Q R S : ℕ) (x : ℚ) (d : ℕ) (Z : Formalism.BasicNotions.TH.Mat R S), Formalism.BasicNotions.TH.IsKC Z → ∀ f ∈ GlobalTheory.KFixIrr.lowOne P Q R S x d, Formalism.BasicNotions.TH.fockAct2 P Q R S Z f ∈ GlobalTheory.KFixIrr.lowOne P Q R S x d := by
  first | exact @GlobalTheory.KFixIrr.LowStable.fockAct2_lowOne | exact GlobalTheory.KFixIrr.LowStable.fockAct2_lowOne | (intros; apply GlobalTheory.KFixIrr.LowStable.fockAct2_lowOne <;> assumption)
end _root_.GlobalTheory.T
