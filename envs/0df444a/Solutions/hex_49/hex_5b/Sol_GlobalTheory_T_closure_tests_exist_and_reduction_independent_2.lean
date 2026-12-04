-- Prove2me | solution 2 for GlobalTheory.T.closure_tests_exist_and_reduction_independent
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T07:51:31.809743+00:00
-- url     : https://prove2.me/submissions/7009f968-9f45-437f-aacd-90f6887a0e77

import Mathlib
import Definitions.hex_54.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ClosureTestsExistAndReductionIndependent
import Definitions.hex_16.hex_d7.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_BaseFacts
import Definitions.hex_3c.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_IsAffineSplitTorusLeft
import Definitions.hex_08.hex_41.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_CompanionTheory
import Definitions.hex_1a.hex_96.Def_Development_AbelianVarietyTheory_Statements_SemistableTorsion_UTorsSt
import Definitions.hex_1a.hex_65.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ClosureTestsExistAndReductionIndependentStatement
import Theorems.hex_8f.hex_70.Thm_GlobalTheory_ZH_Clos_Ext_hasTests_and_indep


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
open ReciprocityTheory.ChartRestriction.G.Out GlobalTheory.ZH Classical
attribute [local instance] SplitExt.free SplitExt.finite MvPolynomial.gradedAlgebra
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : GlobalTheory.UT.LL → ∀ (o Ω : Type) [CommRing o] [Field Ω] [Algebra o Ω] [ArithBase o Ω] (S : ThetaSys o Ω) (ρ : S.Real) (M : RatModel o Ω) (U₀ : M.Z.Opens) (EE : M.Lat S.J), BaseFacts S M U₀ EE → ∀ (Q : Clos ρ M U₀ EE) (ex : Q.Ext), S.Big → ρ.HasGeo → ex.core.HasTests ∧ ex.core.Indep := by
  first | exact @GlobalTheory.ZH.Clos.Ext.hasTests_and_indep | exact GlobalTheory.ZH.Clos.Ext.hasTests_and_indep | (intros; apply GlobalTheory.ZH.Clos.Ext.hasTests_and_indep <;> assumption)
end _root_.GlobalTheory.T
