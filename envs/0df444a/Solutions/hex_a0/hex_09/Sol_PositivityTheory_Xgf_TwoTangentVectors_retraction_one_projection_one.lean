-- Prove2me | solution 1 for PositivityTheory.Xgf.TwoTangentVectors.retraction_one_projection_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T13:38:36.002993+00:00
-- url     : https://prove2.me/submissions/f5308a45-8764-484d-91ab-1d43042a182e

import Definitions.hex_b9.hex_5a.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsTransition
import Definitions.hex_60.hex_29.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IsExcisionNbhdAway
import Definitions.hex_c5.hex_07.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_HolomorphicFamilies_ExpRowsPf
import Definitions.hex_21.hex_bc.Def_Development_WeilBound_CoreStatements_SesquilinearFractions_RetractionTwoProjectionOne
import Theorems.hex_e6.hex_67.Thm_PositivityTheory_Xgf_TwoTangentVectors_retraction_one_inclusion_one
import Theorems.hex_7e.hex_6d.Thm_P2M_PositivityTheory_Xgf_TwoTangentVectors_spec_id__5bb8923df884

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
theorem _root_.solution : retractionOne x ≫ p1 x = 𝟙 _ := Over.OverMorphism.ext (by
  show spMap r1 ≫ spMap i1 = 𝟙 _
  rw [LieTangent.spec_comp, retraction_one_inclusion_one, spec_id'])
end PositivityTheory.Xgf.TwoTangentVectors
