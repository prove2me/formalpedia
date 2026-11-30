-- Prove2me | solution 1 for GlobalTheory.T.valuationSubring_primitiveRoot_sub_one_pow_totient_ratAlg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T02:21:17.354096+00:00
-- url     : https://prove2.me/submissions/fc419978-1d0c-4dc2-8a69-9f4503166ce6

import Mathlib
import Definitions.hex_8d.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ValuationZetaSubOnePowTotient
import Mathlib
import Definitions.hex_15.hex_15.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ValuationZetaSubOnePowTotientStatement
import Theorems.hex_26.hex_09.Thm_GlobalTheory_valuation_zeta_sub_one_pow_totient


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (l : ℕ) [Fact l.Prime] (Ω : Type) [Field Ω] [Algebra ℚ Ω] (A : ValuationSubring Ω) (n : ℕ) (ζ : Ω), 1 ≤ n → IsPrimitiveRoot ζ (l ^ n) → A.valuation (ζ - 1) ^ (l ^ n).totient = A.valuation (l : Ω) := by
  first | exact @GlobalTheory.valuation_zeta_sub_one_pow_totient | exact GlobalTheory.valuation_zeta_sub_one_pow_totient | (intros; apply GlobalTheory.valuation_zeta_sub_one_pow_totient <;> assumption)
end _root_.GlobalTheory.T
