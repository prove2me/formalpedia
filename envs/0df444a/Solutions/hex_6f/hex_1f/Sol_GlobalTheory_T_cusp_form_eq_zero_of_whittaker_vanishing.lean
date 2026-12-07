-- Prove2me | solution 1 for GlobalTheory.T.cusp_form_eq_zero_of_whittaker_vanishing
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T10:38:24.990971+00:00
-- url     : https://prove2.me/submissions/e0c93181-3df1-4b98-99dc-3f09b50894d4

import Mathlib
import Definitions.hex_aa.hex_24.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CuspFormEqZeroOfWhittakerVanishing
import Definitions.hex_b7.hex_b2.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsRapidInf
import Definitions.hex_ca.hex_df.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__StrongMultiplicityOne_59bf7b91776426f4
import Definitions.hex_65.hex_e6.Def_GroundTheory_AutomorphicForms_MultiplicityOne_Injective
import Definitions.hex_48.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CuspFormEqZeroOfWhittakerVanishingStatement
import Theorems.hex_67.hex_6c.Thm_GlobalTheory_JSW_eq_zero_of_whit_eq_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain GlobalTheory.CuspRep Formalism.UG GlobalTheory.LFun Matrix
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] [IsTotallyComplex E] (a : ℕ) (φ : Sm E a), IsCuspForm φ → (∀ g, GlobalTheory.JSW.whit φ.1 g = 0) → φ = 0 := by
  first | exact @GlobalTheory.JSW.eq_zero_of_whit_eq_zero | exact GlobalTheory.JSW.eq_zero_of_whit_eq_zero | (intros; apply GlobalTheory.JSW.eq_zero_of_whit_eq_zero <;> assumption)
end _root_.GlobalTheory.T
