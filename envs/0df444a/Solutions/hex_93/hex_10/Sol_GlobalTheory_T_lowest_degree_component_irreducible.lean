-- Prove2me | solution 1 for GlobalTheory.T.lowest_degree_component_irreducible
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T15:21:04.916056+00:00
-- url     : https://prove2.me/submissions/7eac3273-0961-4fd8-b5cb-6b1a72c53990

import Mathlib
import Definitions.hex_5a.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LowestDegreeComponentIrreducible
import Mathlib
import Definitions.hex_10.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TprodMemTensSpan
import Definitions.hex_e5.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LowestDegreeComponentIrreducibleStatement
import Theorems.hex_f6.hex_83.Thm_GlobalTheory_AutMult_IsTensorMap_apply
import Theorems.hex_2a.hex_f6.Thm_GlobalTheory_LowIrr_lowOne_irreducible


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
theorem _root_.solution : ∀ (P Q R S : ℕ) (x : ℚ) (k k' : ℕ), P ≤ R → Q ≤ S → 0 < k → 0 < k' → x - Formalism.BasicNotions.TH.cPair R S = k → x + Formalism.BasicNotions.TH.cPair R S = k' → ∀ N : Submodule ℂ (Formalism.BasicNotions.TH.Pol P Q R S), N ≤ GlobalTheory.KFixIrr.lowOne P Q R S x (P * k + Q * k') → (∀ Z : Formalism.BasicNotions.TH.Mat R S, Formalism.BasicNotions.TH.IsKC Z → ∀ f ∈ N, Formalism.BasicNotions.TH.fockAct2 P Q R S Z f ∈ N) → N = ⊥ ∨ N = GlobalTheory.KFixIrr.lowOne P Q R S x (P * k + Q * k') := by
  first | exact @GlobalTheory.LowIrr.lowOne_irreducible | exact GlobalTheory.LowIrr.lowOne_irreducible | (intros; apply GlobalTheory.LowIrr.lowOne_irreducible <;> assumption)
end _root_.GlobalTheory.T
