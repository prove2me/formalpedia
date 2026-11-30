-- Prove2me | solution 1 for GlobalTheory.T.sH_of_isField_finiteType_of_isAlgClosed
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T19:25:49.893345+00:00
-- url     : https://prove2.me/submissions/cd397ffb-0e2e-477e-bdd9-e10fcc62d67f

import Mathlib
import Definitions.hex_c3.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteTypeFieldStrictlyHenselian
import Mathlib
import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_b8.hex_02.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteTypeFieldStrictlyHenselianStatement
import Theorems.hex_2b.hex_a3.Thm_GlobalTheory_field_finiteType_algClosed_SH


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.EtC
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (k B : Type) [Field k] [IsAlgClosed k] [CommRing B] [Algebra k B] [Algebra.FiniteType k B], IsField B → SH B := by
  first | (exact @GlobalTheory.field_finiteType_algClosed_SH) | (exact GlobalTheory.field_finiteType_algClosed_SH) | (intros; apply GlobalTheory.field_finiteType_algClosed_SH  <;> assumption)
end _root_.GlobalTheory.T
