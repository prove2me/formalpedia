-- Prove2me | solution 1 for GlobalTheory.T.exists_derivation_extend_adicCompletion_localization
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T14:02:22.372176+00:00
-- url     : https://prove2.me/submissions/bdb2169c-f047-44bb-bd40-2f6f5e61fa75

import Mathlib
import Definitions.hex_2b.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsDerivationExtendAdicCompletionLocalization
import Mathlib
import Definitions.hex_a7.hex_44.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsDerivationExtendAdicCompletionLocalizationStatement
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_2f.hex_00.Thm_GlobalTheory_derivation_extend_completion_localization_atPrime
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing TensorProduct
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (S : Type) [CommRing S] (P : Ideal S) [P.IsPrime] (d : Derivation ℤ S S), ∃ D : Derivation ℤ (AdicCompletion (maximalIdeal (Localization.AtPrime P)) (Localization.AtPrime P)) (AdicCompletion (maximalIdeal (Localization.AtPrime P)) (Localization.AtPrime P)), ∀ x, D (algebraMap S _ x) = algebraMap S _ (d x) := by
  first | exact @GlobalTheory.derivation_extend_completion_localization_atPrime | exact GlobalTheory.derivation_extend_completion_localization_atPrime | (intros; apply GlobalTheory.derivation_extend_completion_localization_atPrime <;> assumption)
end _root_.GlobalTheory.T
