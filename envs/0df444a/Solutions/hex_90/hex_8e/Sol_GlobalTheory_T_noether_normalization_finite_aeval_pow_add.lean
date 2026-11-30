-- Prove2me | solution 1 for GlobalTheory.T.noether_normalization_finite_aeval_pow_add
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T17:07:52.985936+00:00
-- url     : https://prove2.me/submissions/8caa4396-5e97-4a2f-8823-1406e888ddfa

import Mathlib
import Definitions.hex_91.hex_62.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NoetherNormalizationFiniteAevalPowAdd
import Mathlib
import Definitions.hex_cb.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NoetherNormalizationFiniteAevalPowAddStatement
import Theorems.hex_a3.hex_30.Thm_GlobalTheory_noether_trick


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (k A : Type) [Field k] [CommRing A] [Algebra k A] (t a : A), (Polynomial.aeval (R := k) t).Finite → ∃ M : ℕ, (Polynomial.aeval (R := k) (t ^ M + a)).Finite := by
  first | exact @GlobalTheory.noether_trick | exact GlobalTheory.noether_trick | (intros; apply GlobalTheory.noether_trick <;> assumption)
end _root_.GlobalTheory.T
