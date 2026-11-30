-- Prove2me | solution 1 for GlobalTheory.T.etale_prod_of_etale
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T01:30:27.605435+00:00
-- url     : https://prove2.me/submissions/364c4353-92b0-4f1a-a6bb-2fbd44eed36d

import Mathlib
import Definitions.hex_6e.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleProdOfEtale
import Mathlib
import Definitions.hex_85.hex_15.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleProdOfEtaleStatement
import Theorems.hex_0b.hex_86.Thm_GlobalTheory_etale_prod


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
theorem _root_.solution : ∀ (B A₁ A₂ : Type) [CommRing B] [CommRing A₁] [CommRing A₂] [Algebra B A₁] [Algebra B A₂], Algebra.Etale B A₁ → Algebra.Etale B A₂ → Algebra.Etale B (A₁ × A₂) := by
  first | (exact @GlobalTheory.etale_prod) | (exact GlobalTheory.etale_prod) | (intros; apply GlobalTheory.etale_prod <;> assumption)
end _root_.GlobalTheory.T
