-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Rec.comp_eq_of_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T00:00:53.732374+00:00
-- url     : https://prove2.me/submissions/7d24c86d-3ebd-4b42-b203-4a5f6d3d6681

import Mathlib
import Definitions.hex_42.hex_d9.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_CInfGood
import Definitions.hex_f7.hex_db.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_BcMapBcVec
import Definitions.hex_ef.hex_24.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_FlatChernWeightEqOfIndependence
import Definitions.hex_8b.hex_a6.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_OnbMat
import Definitions.hex_42.hex_25.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_RegularFormsIsBundleProjectiveCover
import Definitions.hex_17.hex_e9.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_TwistedDualRegularFormsFiniteCover
import Definitions.hex_30.hex_41.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_CuspOnto
import Definitions.hex_c4.hex_03.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_AdelicGLLastRowAndDetModuleUnderLeftMultiplicati
import Definitions.hex_b2.hex_f7.Def_Development_AutomorphicSpectrum_Definitions_DivisibilityTowers_GoodOrigin
import Definitions.hex_93.hex_3e.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_LamLevel
import Definitions.hex_a6.hex_f8.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_ThmFlatA
import Definitions.hex_80.hex_9f.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_FlatDegree
import Definitions.hex_0e.hex_a7.Def_Development_AutomorphicSpectrum_Statements_MetricStatements_SmallOnTower
import Definitions.hex_bd.hex_c7.Def_Development_AutomorphicSpectrum_Statements_MetricStatements_RankBound
import Definitions.hex_7d.hex_0b.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsProbabilityMeasureMuPart
import Definitions.hex_32.hex_1e.Def_Formalism_LocalToGlobal_ProjectiveLattices_CompHt
import Definitions.hex_23.hex_ec.Def_Formalism_LocalToGlobal_IndefiniteForms_IndefiniteTree_RealCubicMeans_LogMeanShares_LogMeanStatements_HSClaim
import Definitions.hex_ea.hex_a6.Def_Formalism_LocalToGlobal_IndefiniteForms_IndefiniteTree_RealCubicMeans_LogMeanShares_LogMeanStatements_ShareLow
import Definitions.hex_0a.hex_8b.Def_Formalism_LocalToGlobal_IndefiniteForms_IndefiniteTree_RealCubicMeans_LogMeanShares_LogMeanStatements_LineDegreeClosedFormula
import Definitions.hex_b4.hex_69.Def_GroundTheory_HeightsAndTheta_Heights_ArithmeticBezout_SpecFirstDetFormNeZero
import Definitions.hex_f0.hex_d8.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_SectionsGenericIndicators
import Definitions.hex_ec.hex_94.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsClopenIntegralOfSmoothOverField
import Definitions.hex_21.hex_53.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_TaylorDiscriminants_WickVanishing_GGConn
import Definitions.hex_cc.hex_42.Def_Formalism_LocalToGlobal_ProjectiveLattices_XcLat
import Definitions.hex_ee.hex_e9.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_AllWeightSectionsCompat
import Theorems.hex_00.hex_fc.Thm_GlobalTheory_Retract_smooth
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_42.hex_6c.Thm_GlobalTheory_isReduced_isNormalScheme_isLocallyNoetherian_of_smooth_over_field
import Theorems.hex_18.hex_12.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_ext


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Filter Topology
open Formalism.L2.Pj ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.AR.Up ReciprocityTheory.ChartRestriction.G.AR.Inst Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta
open GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Rec
open scoped Matrix
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Rec
open AlgebraicGeometry CategoryTheory Limits
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E} {Dw : Datum H}
  {l : Level H} {Xo : Moduli Dw l} {c : Coeff l}
namespace GlobalTheory.CompanionTheory.Ar.Rec
theorem _root_.solution {Z Z' : Comp Xo c} {p : Xo.XF c} (hp : p ∈ (Z : Set (Xo.XF c)))
    (hp' : p ∈ (Z' : Set (Xo.XF c))) : Z' = Z := by
  have hs0 := Xo.smooth
  have hs1 : Smooth Xo.s := SmoothOfRelativeDimension.smooth Dw.dim Xo.s
  have hs : Smooth (strK (Xo := Xo) (c := c)) := inferInstance
  obtain ⟨-, hN, -⟩ := GlobalTheory.isReduced_isNormalScheme_isLocallyNoetherian_of_smooth_over_field c.F (Xo.XF c) strK hs
  have hN' : GlobalTheory.IsNormalScheme (Xo.XF c) := by first | exact hN | exact GlobalTheory.IsNormalScheme.of_pred hN
  have ho : IsOpen (Z : Set (Xo.XF c)) := GlobalTheory.IsNormalScheme.isOpen_of_mem_irreducibleComponents Z.2
  have hg := (Z'.2.1 : IsIrreducible (Z' : Set (Xo.XF c))).isGenericPoint_genericPoint
    (isClosed_of_mem_irreducibleComponents _ Z'.2)
  have h1 : (Z'.2.1 : IsIrreducible (Z' : Set (Xo.XF c))).genericPoint ∈ (Z : Set (Xo.XF c)) :=
    (hg.mem_open_set_iff ho).2 ⟨p, hp', hp⟩
  have hle : (Z' : Set (Xo.XF c)) ⊆ Z := (hg.mem_closed_set_iff (isClosed_of_mem_irreducibleComponents _ Z.2)).1 h1
  exact Subtype.ext (hle.antisymm (Z'.2.2 Z.2.1 hle))
end GlobalTheory.CompanionTheory.Ar.Rec
