-- Prove2me | solution 1 for GlobalTheory.T.free_module_complement_support_compact
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T01:36:15.094872+00:00
-- url     : https://prove2.me/submissions/cce6226e-756e-4f2a-88cc-62e960887676

import Mathlib
import Definitions.hex_ab.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SupportOfQuotientFlatModule
import Mathlib
import Definitions.hex_6a.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FreeModuleComplementSupportCompact
import Theorems.hex_04.hex_cd.Thm_GlobalTheory_isCompact_compl_support_quotient_span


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
theorem _root_.solution : ∀ (R M : Type) [CommRing R] [AddCommGroup M] [Module R M] [Module.Finite R M] [Module.Flat R M] (r : ℕ), (∀ p : PrimeSpectrum R, Module.rankAtStalk M p = r) → ∀ s : Fin r → M, IsCompact (Module.support R (M ⧸ Submodule.span R (Set.range s)))ᶜ := by
  first | (exact @GlobalTheory.isCompact_compl_support_quotient_span) | (exact GlobalTheory.isCompact_compl_support_quotient_span) | (intros; apply GlobalTheory.isCompact_compl_support_quotient_span  <;> assumption)
end _root_.GlobalTheory.T
