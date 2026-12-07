-- Prove2me | solution 1 for GlobalTheory.T.infinite_part_identity
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T21:21:51.773847+00:00
-- url     : https://prove2.me/submissions/84ecf7f1-28a2-46a5-8eca-25d69d2421b2

import Mathlib
import Definitions.hex_49.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InfinitePartIdentity
import Definitions.hex_a8.hex_8b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_TieTest
import Definitions.hex_3b.hex_4f.Def_Development_AbelianVarietyTheory_Statements_PlaceShiftStatements_SizeAt
import Definitions.hex_07.hex_2d.Def_Development_AbelianVarietyTheory_Statements_PlaceShiftStatements_InfClassAt
import Definitions.hex_a2.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InfinitePartIdentityStatement
import Theorems.hex_9e.hex_2c.Thm_Formalism_FourierDecayAlt_P_Qx6_HatData_Rep_apply
import Theorems.hex_37.hex_f3.Thm_GlobalTheory_DimPartsCompare_DimPartsAny_first
import Theorems.hex_18.hex_69.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ClassZetaValuationBounds_ToricDenominatorLevel_exact
import Theorems.hex_31.hex_6d.Thm_GlobalTheory_QuotientNormCoisometry_ipa_tie


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.BigTop GlobalTheory.BigTop.Fun GlobalTheory.SumSize
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : Bundle → SetAt → InfK → IPa @Comparison₂ := by
  first | exact @GlobalTheory.QuotientNormCoisometry.ipa_tie | exact GlobalTheory.QuotientNormCoisometry.ipa_tie | (intros; apply GlobalTheory.QuotientNormCoisometry.ipa_tie <;> assumption)
end _root_.GlobalTheory.T
