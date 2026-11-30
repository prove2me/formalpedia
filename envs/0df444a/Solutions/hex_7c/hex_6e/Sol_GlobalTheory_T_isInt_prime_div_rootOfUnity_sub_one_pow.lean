-- Prove2me | solution 1 for GlobalTheory.T.isInt_prime_div_rootOfUnity_sub_one_pow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T12:47:58.369797+00:00
-- url     : https://prove2.me/submissions/936fb926-86a2-4244-a96a-e95cb95cd48e

import Mathlib
import Definitions.hex_6c.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsIntPrimeDivRootOfUnitySubOnePow
import Definitions.hex_6a.hex_90.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NotCoboundaryConstantOne
import Definitions.hex_95.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_KummerTowerQqPowLevelEqQ
import Definitions.hex_f5.hex_53.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsIntPrimeDivRootOfUnitySubOnePowStatement
import Theorems.hex_43.hex_76.Thm_GlobalTheory_K5_PDiv_pdiv


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.K5 GlobalTheory.KumDlog
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (p : ℕ) [Fact p.Prime] (Ω : Type) [Field Ω] [Algebra (O0 p) Ω], ∀ (T : Tower p Ω) (j s : ℕ), 1 ≤ j → s ≤ Nat.totient (p ^ j) → IsInt p ((p : Ω) / (T.ζ j - 1) ^ s) := by
  first | exact @GlobalTheory.K5.PDiv.pdiv | exact GlobalTheory.K5.PDiv.pdiv | (intros; apply GlobalTheory.K5.PDiv.pdiv <;> assumption)
end _root_.GlobalTheory.T
