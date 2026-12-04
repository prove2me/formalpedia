-- Prove2me | solution 1 for GlobalTheory.UnifPullGuards.unifBaseChange_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T08:49:59.823477+00:00
-- url     : https://prove2.me/submissions/62c45b0b-060f-442c-8aeb-c4fc1a927788

import Mathlib
import Definitions.hex_a7.hex_8d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifBaseChangeSt
import Definitions.hex_f5.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_UniformisationBaseChange
import Definitions.hex_93.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_TwistedPrincipalPolarisationSectionsBaseChange
import Definitions.hex_22.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_AbelianSchemeLawsUnconditional
import Definitions.hex_42.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_SelfTorusExtensionCoordValuesEqOne
import Definitions.hex_f8.hex_f2.Def_Development_AbelianVarietyTheory_Counterexamples_UniformisationSurvey_MapPowLeOfIsPullUnif
import Theorems.hex_04.hex_2b.Thm_GlobalTheory_abelianSchemeLaws_all
import Theorems.hex_ec.hex_9f.Thm_GlobalTheory_globalFns_holds
import Theorems.hex_50.hex_08.Thm_GlobalTheory_polBaseChange_holds
import Theorems.hex_f2.hex_06.Thm_GlobalTheory_twistBaseChange
import Theorems.hex_42.hex_54.Thm_GlobalTheory_unifBaseChange


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.UnifPullGuards
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
set_option autoImplicit false
namespace GlobalTheory.UnifPullGuards
namespace _root_.GlobalTheory.UnifPullGuards
theorem _root_.solution : _root_.ReciprocityTheory.ChartRestriction.G.Out.UnifBaseChangeSt :=
  _root_.GlobalTheory.unifBaseChange _root_.GlobalTheory.polBaseChange_holds
    _root_.GlobalTheory.globalFns_holds _root_.GlobalTheory.abelianSchemeLaws_all.1.secBaseChange
    _root_.GlobalTheory.twistBaseChange
end _root_.GlobalTheory.UnifPullGuards
end GlobalTheory.UnifPullGuards
