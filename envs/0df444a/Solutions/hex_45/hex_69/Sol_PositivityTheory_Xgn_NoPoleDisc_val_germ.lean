-- Prove2me | solution 1 for PositivityTheory.Xgn.NoPoleDisc.val_germ
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T00:34:17.11082+00:00
-- url     : https://prove2.me/submissions/e44d2d4b-f91e-4195-9429-9fe788109f59

import Mathlib
import Definitions.hex_5c.hex_cc.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_BdryChart
import Definitions.hex_9a.hex_39.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsFlatAnIffIsConstMul
import Definitions.hex_fd.hex_53.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_LevelSectionsExactKernelLocusOpen
import Definitions.hex_33.hex_ea.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_ClopenCondOnto
import Definitions.hex_4f.hex_f8.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_PointEqOfSubsingleton
import Definitions.hex_f8.hex_01.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_BlowupProjections_BlowupProjStatement
import Definitions.hex_f0.hex_20.Def_P2M_Def_Development_AutomorphicSpectrum_PublishedTheorems_Geometry__GagaSections_c8ce35651d051f04
import Definitions.hex_0c.hex_c7.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsGenericFlag
import Definitions.hex_c6.hex_54.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_ExistsHolomorphicChartAtPoint
import Definitions.hex_07.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SpanFinrankMaximalIdealLeNcardOfLeSupSq
import Definitions.hex_d9.hex_dd.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ValueLocallyRegularFunction
import Definitions.hex_63.hex_22.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_ImportsBisAlt
import Definitions.hex_bd.hex_08.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_ExistsHolomorphicDiscAvoidingPole
import Theorems.hex_19.hex_88.Thm_GlobalTheory_CompanionTheory_Ar_SectionNear_germ_closedPoint
import Theorems.hex_71.hex_76.Thm_GlobalTheory_CompanionTheory_Ar_SectionNear_spMap_fromSpec_appLE
import Theorems.hex_a6.hex_e0.Thm_PositivityTheory_Xgn_HolomorphicChart_centre_mem
import Theorems.hex_59.hex_1f.Thm_PositivityTheory_Xgn_HolomorphicChart_top_le_iff
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Fl GlobalTheory.CompanionTheory.Ar.Flat Filter Topology Metric
open PositivityTheory PositivityTheory.Xgn PositivityTheory.Xgn.NoPoleDisc
open PositivityTheory.Xgn.HolomorphicChart
variable {X : Scheme.{0}} {Ω : Type} [Field Ω] {ξ : Sp Ω ⟶ X}
namespace PositivityTheory.Xgn.NoPoleDisc
theorem _root_.solution {V : X.Opens} (hV : IsAffineOpen V) (χ : Γ(X, V) →+* ℂ) (v : Γ(X, V)) :
    (Scheme.stalkClosedPointTo (spMap χ ≫ hV.fromSpec)).hom
      (X.presheaf.germ V (centre (spMap χ ≫ hV.fromSpec)) (centre_mem hV χ) v) = χ v := by
  have e₂ := (top_le_iff _ V).2 (centre_mem hV χ)
  have k := SectionNear.germ_closedPoint (R := CommRingCat.of ℂ) (spMap χ ≫ hV.fromSpec) V (centre_mem hV χ) e₂
  exact congrArg (fun φ => φ.hom v) (k.trans (SectionNear.spMap_fromSpec_appLE hV χ e₂))
end PositivityTheory.Xgn.NoPoleDisc
