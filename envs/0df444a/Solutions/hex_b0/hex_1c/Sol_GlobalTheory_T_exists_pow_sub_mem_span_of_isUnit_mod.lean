-- Prove2me | solution 1 for GlobalTheory.T.exists_pow_sub_mem_span_of_isUnit_mod
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T13:29:57.898198+00:00
-- url     : https://prove2.me/submissions/6b35d2f2-bc4a-44ee-8fcb-c830685f54db

import Mathlib
import Definitions.hex_88.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPowSubMemSpanOfIsUnitModOfIsAlgClosed
import Definitions.hex_4c.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsExcisionNbhdSelf
import Definitions.hex_bb.hex_60.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPowSubMemSpanOfIsUnitModOfIsAlgClosedStatement
import Theorems.hex_06.hex_e5.Thm_GlobalTheory_exists_pow_sub_mem_span_of_isUnit_mod_of_isAlgClosed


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
theorem _root_.solution : ∀ (k B : Type) [Field k] [IsAlgClosed k] [CommRing B] [IsDedekindDomain B] [Algebra k B] [Algebra.FiniteType k B] (q : ℕ), IsUnit (q : k) → ∀ f : B, f ≠ 0 → ∀ b c : B, b * c - 1 ∈ Ideal.span {f} → ∃ r : B, b - r ^ q ∈ Ideal.span {f} := by
  first | (exact @GlobalTheory.exists_pow_sub_mem_span_of_isUnit_mod_of_isAlgClosed) | (exact GlobalTheory.exists_pow_sub_mem_span_of_isUnit_mod_of_isAlgClosed) | (intros; apply GlobalTheory.exists_pow_sub_mem_span_of_isUnit_mod_of_isAlgClosed  <;> assumption)
end _root_.GlobalTheory.T
