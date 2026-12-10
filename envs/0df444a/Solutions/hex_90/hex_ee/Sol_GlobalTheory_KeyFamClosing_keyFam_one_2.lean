-- Prove2me | solution 2 for GlobalTheory.KeyFamClosing.keyFam_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-10T04:46:52.994785+00:00
-- url     : https://prove2.me/submissions/74e8b7c2-768c-4e89-bd67-4dce274d9f92

import Mathlib
import Definitions.hex_8d.hex_5d.Def_Development_AbelianVarietyTheory_Definitions_KeyFormula_KeyRootOfKeyFormula
import Definitions.hex_6d.hex_9d.Def_Development_AbelianVarietyTheory_Statements_FundamentalDomains_KeyFormulaPowOfKeyFormula
import Definitions.hex_50.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_KeyFamOfKeyFormula
import Definitions.hex_82.hex_80.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExactKeyFormulaProofStatement
import Definitions.hex_3a.hex_40.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_KeyFamOne
import Theorems.hex_0f.hex_69.Thm_GlobalTheory_KeyFamOfExact_keyFam_of_keyFormula
import Theorems.hex_f5.hex_58.Thm_GlobalTheory_T_exactKeyFormula_proof


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj MeasureTheory
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.KeyCl
open GlobalTheory GlobalTheory.KeyFamClosing
namespace GlobalTheory.KeyFamClosing
theorem _root_.solution : KeyFam fun _ => 1 :=
  GlobalTheory.KeyFamOfExact.keyFam_of_keyFormula GlobalTheory.T.exactKeyFormula_proof
end GlobalTheory.KeyFamClosing
