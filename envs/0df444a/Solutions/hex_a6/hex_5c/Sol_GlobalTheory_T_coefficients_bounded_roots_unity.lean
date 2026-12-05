-- Prove2me | solution 1 for GlobalTheory.T.coefficients_bounded_roots_unity
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T22:52:26.462378+00:00
-- url     : https://prove2.me/submissions/5cf91de8-ede8-499d-b1e5-5e1e1adfe45c

import Mathlib
import Definitions.hex_12.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoefficientsBoundedRootsUnity
import Mathlib
import Definitions.hex_60.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrobeniusPowRootOfUnity
import Definitions.hex_96.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoefficientsBoundedRootsUnityStatement
import Theorems.hex_41.hex_96.Thm_GlobalTheory_LKRes_ResSplit_vandermonde_integral_of_roots_of_unity


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory.DiscreteGroups.LocalClassField GlobalTheory.LKRes GlobalTheory.LKRes.ResSplit
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (p : ℕ) [Fact p.Prime] (N r : ℕ), ¬ p ∣ N → ∀ (w : Fin r → PadicAlgCl p), (∀ s, w s ^ N = 1) → Function.Injective w → ∀ (c : Fin r → PadicAlgCl p), (∀ s, ‖∑ j : Fin r, c j * w s ^ (j : ℕ)‖ ≤ 1) → ∀ j, ‖c j‖ ≤ 1 := by
  first | exact @GlobalTheory.LKRes.ResSplit.vandermonde_integral_of_roots_of_unity | exact GlobalTheory.LKRes.ResSplit.vandermonde_integral_of_roots_of_unity | (intros; apply GlobalTheory.LKRes.ResSplit.vandermonde_integral_of_roots_of_unity <;> assumption)
end _root_.GlobalTheory.T
