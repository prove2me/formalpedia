-- Prove2me | solution 1 for GlobalTheory.T.natCard_quot_smul_le_pow_finrank
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T01:44:21.897203+00:00
-- url     : https://prove2.me/submissions/cb5ac976-428f-42e7-932f-3300064b1d8a

import Mathlib
import Definitions.hex_5f.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NatCardQuotSmulTopLePowFinrank
import Mathlib
import Definitions.hex_f2.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NatCardQuotSmulTopLePowFinrankStatement
import Theorems.hex_e0.hex_6f.Thm_GlobalTheory_natCard_quot_smul_top_le_pow_finrank


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] (La : Type) [AddCommGroup La] [Module (𝓞 E) La], Module.Finite (𝓞 E) La → Module.Projective (𝓞 E) La → ∀ (I : Ideal (𝓞 E)) (g : ℕ), g.Prime → Ideal.absNorm I = g → Finite (La ⧸ I • (⊤ : Submodule (𝓞 E) La)) ∧ Nat.card (La ⧸ I • (⊤ : Submodule (𝓞 E) La)) ≤ g ^ Module.finrank (𝓞 E) La := by
  first | exact @GlobalTheory.natCard_quot_smul_top_le_pow_finrank | exact GlobalTheory.natCard_quot_smul_top_le_pow_finrank | (intros; apply GlobalTheory.natCard_quot_smul_top_le_pow_finrank <;> assumption)
end _root_.GlobalTheory.T
