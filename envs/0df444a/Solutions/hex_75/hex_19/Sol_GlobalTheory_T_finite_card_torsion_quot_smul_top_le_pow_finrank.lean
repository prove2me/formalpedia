-- Prove2me | solution 1 for GlobalTheory.T.finite_card_torsion_quot_smul_top_le_pow_finrank
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T01:31:17.059695+00:00
-- url     : https://prove2.me/submissions/fabb8967-1807-4514-bfcd-9807089e5910

import Mathlib
import Definitions.hex_04.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteCardTorsionQuotSmulTopLePowFinrank
import Mathlib
import Definitions.hex_b2.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteCardTorsionQuotSmulTopLePowFinrankStatement
import Theorems.hex_e2.hex_6c.Thm_GlobalTheory_TorsionCount_torsion_card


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
theorem _root_.solution : ∀ (R : Type) [CommRing R] [IsDedekindDomain R] (M : Type) [AddCommGroup M] [Module R M] [Module.Finite R M] [Module.Projective R M] (I J : Ideal R), I.IsMaximal → Finite (R ⧸ I) → J ≠ ⊥ → Finite {y : M ⧸ J • (⊤ : Submodule R M) // ∀ a ∈ I, a • y = 0} ∧ Nat.card {y : M ⧸ J • (⊤ : Submodule R M) // ∀ a ∈ I, a • y = 0} ≤ Nat.card (R ⧸ I) ^ Module.finrank R M := by
  first | exact @GlobalTheory.TorsionCount.torsion_card | exact GlobalTheory.TorsionCount.torsion_card | (intros; apply GlobalTheory.TorsionCount.torsion_card <;> assumption)
end _root_.GlobalTheory.T
