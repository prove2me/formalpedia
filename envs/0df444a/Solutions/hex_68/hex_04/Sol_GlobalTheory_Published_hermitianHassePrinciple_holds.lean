-- Prove2me | solution 1 for GlobalTheory.Published.hermitianHassePrinciple_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T06:27:44.700186+00:00
-- url     : https://prove2.me/submissions/a636a3f7-8b78-4ca4-95bd-116c27cb6a53

import Mathlib
import Definitions.hex_34.hex_35.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_ExistsOrthonormalOfUnimodular
import Definitions.hex_56.hex_ec.Def_Development_AbelianVarietyTheory_PublishedTheorems_GlobalTheta_HermitianHassePrincipleHolds
import Theorems.hex_76.hex_74.Thm_GlobalTheory_HermGlobal_congr_of_local
import Theorems.hex_e7.hex_ce.Thm_GlobalTheory_HermLocal_congr_of_local


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain
open scoped Matrix TensorProduct ComplexConjugate
open GlobalTheory.LocalQuad GlobalTheory.LocalQuad.HermClass
open GlobalTheory GlobalTheory.Published
open GlobalTheory.HermGlobal
namespace GlobalTheory.Published
theorem _root_.solution : HermitianHassePrinciple :=
  fun _ _ _ _ _ _ _ _ _ hσ _ _ _ hG hG' hd hd' hf hi => congr_of_local hσ hG hG' hd hd' hf hi
end GlobalTheory.Published
