-- Prove2me | solution 1 for PositivityTheory.Xgf.TwoTangentVectors.retraction_one_projection_two
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T13:37:39.535728+00:00
-- url     : https://prove2.me/submissions/920ffaee-735b-4023-bfdf-8ef916ba73da

import Definitions.hex_b9.hex_5a.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsTransition
import Definitions.hex_60.hex_29.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IsExcisionNbhdAway
import Definitions.hex_c5.hex_07.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_HolomorphicFamilies_ExpRowsPf
import Definitions.hex_21.hex_bc.Def_Development_WeilBound_CoreStatements_SesquilinearFractions_RetractionTwoProjectionOne
import Theorems.hex_9f.hex_55.Thm_PositivityTheory_Xgf_TwoTangentVectors_retraction_one_inclusion_two

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open Matrix GlobalTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Fl
noncomputable section
open PositivityTheory PositivityTheory.Xgf PositivityTheory.Xgf.TwoTangentVectors
variable {X : Scheme.{0}} {G : Over X} [GrpObj G] (x : Sp ℂ ⟶ X)
namespace PositivityTheory.Xgf.TwoTangentVectors
theorem _root_.solution : retractionOne x ≫ p2 x = LieTangent.epsScale x 0 := Over.OverMorphism.ext (by
  show spMap r1 ≫ spMap i2 = Spec.map (CommRingCat.ofHom (GlobalTheory.CompanionTheory.Ar.epsMul 0))
  rw [LieTangent.spec_comp, retraction_one_inclusion_two])
end PositivityTheory.Xgf.TwoTangentVectors
