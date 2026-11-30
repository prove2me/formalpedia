-- Prove2me | solution 1 for PositivityTheory.Xgn.HolomorphicChart.stdSmooth
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T17:08:47.439982+00:00
-- url     : https://prove2.me/submissions/fdc85a39-22b6-4753-95ff-5c329b8cbd51

import Mathlib
import Definitions.hex_5c.hex_cc.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_BdryChart
import Definitions.hex_9a.hex_39.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsFlatAnIffIsConstMul
import Definitions.hex_fd.hex_53.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_LevelSectionsExactKernelLocusOpen
import Definitions.hex_33.hex_ea.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_ClopenCondOnto
import Definitions.hex_4f.hex_f8.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_PointEqOfSubsingleton
import Definitions.hex_f8.hex_01.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_BlowupProjections_BlowupProjStatement
import Definitions.hex_f0.hex_20.Def_P2M_Def_Development_AutomorphicSpectrum_PublishedTheorems_Geometry__GagaSections_c8ce35651d051f04
import Definitions.hex_0c.hex_c7.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsGenericFlag
import Definitions.hex_8e.hex_d0.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AnChart
import Definitions.hex_dc.hex_86.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_DifferentiableOnOfTendstoLocallyUniformlyOn
import Definitions.hex_c6.hex_54.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_ExistsHolomorphicChartAtPoint
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul



set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Fl GlobalTheory.CompanionTheory.Ar.Flat Filter Topology Metric
open PositivityTheory PositivityTheory.Xgn PositivityTheory.Xgn.HolomorphicChart
namespace PositivityTheory.Xgn.HolomorphicChart
theorem _root_.solution {K A A' : Type} [Field K] [CommRing A] [Algebra K A] [CommRing A'] [Algebra K A'] [Algebra A A']
    [IsScalarTower K A A'] (g : A) [IsLocalization.Away g A'] [Algebra.Smooth K A] [Nontrivial A] {d : ℕ} (z : Fin d → A)
    (hli : LinearIndependent A (fun i => KaehlerDifferential.D K A (z i)))
    (hsp : Submodule.span A (Set.range fun i => KaehlerDifferential.D K A (z i)) = ⊤) :
    Algebra.IsStandardSmoothOfRelativeDimension d K A' := by
  let b : Module.Basis (Fin d) A Ω[A⁄K] := Module.Basis.mk hli hsp.ge
  have : Algebra.IsStandardSmooth K A := Algebra.IsStandardSmooth.of_basis_kaehlerDifferential b (by
    rintro _ ⟨i, rfl⟩; exact ⟨z i, by simp [b]⟩)
  have : Algebra.IsStandardSmoothOfRelativeDimension d K A :=
    (Algebra.IsStandardSmoothOfRelativeDimension.iff_of_isStandardSmooth d).2 (by simpa using rank_eq_card_basis b)
  have := Algebra.IsStandardSmoothOfRelativeDimension.localization_away (S := A') g
  simpa using Algebra.IsStandardSmoothOfRelativeDimension.trans d 0 K A A'
end PositivityTheory.Xgn.HolomorphicChart
