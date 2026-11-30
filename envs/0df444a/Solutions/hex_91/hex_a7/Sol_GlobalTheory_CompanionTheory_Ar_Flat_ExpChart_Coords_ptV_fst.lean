-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Flat.ExpChart.Coords.ptV_fst
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T10:48:38.722919+00:00
-- url     : https://prove2.me/submissions/21e7def5-fcaa-4afe-8ccb-7dd95a553f38

import Mathlib
import Definitions.hex_a7.hex_e3.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_OneLeftSpMap
import Definitions.hex_99.hex_82.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_AppLEBasicOpenIsStandardSmooth
import Definitions.hex_60.hex_c4.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsDualElements
import Definitions.hex_cf.hex_91.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_DerivationVanishingConstants
import Definitions.hex_6d.hex_30.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsExpChartStandardSmooth
import Theorems.hex_c7.hex_94.Thm_P2M_GlobalTheory_CompanionTheory_Ar_Flat_ExpChart_Coords_spMap_comp__4143f2e1270a
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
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
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Flat GlobalTheory.CompanionTheory.Ar.Flat.ExpChart GlobalTheory.CompanionTheory.Ar.Flat.ExpChart.Coords
open GlobalTheory.HolHom GlobalTheory.CompanionTheory.Ar.Flat.ExpChart
variable {R C D : Type} [CommRing R] [CommRing C] [CommRing D]
variable (G : Over (Sp R)) [GrpObj G]
variable {G} {E : Type} [AddCommGroup E] [Module R E]
namespace GlobalTheory.CompanionTheory.Ar.Flat.ExpChart.Coords
theorem _root_.solution (M : LieModel G (𝟙 (Sp R)) E) (β : R →+* C) (w : E) :
    spMap (TrivSqZeroExt.fstHom C C C).toRingHom ≫ ptV M β w = ptU G β := by
  rw [ptU, ← M.tan w, ← Category.assoc, ← Category.assoc]
  congr 1
  show spMap _ ≫ spMap _ = spMap _ ≫ spMap _
  rw [← spMap_comp', ← spMap_comp']
  congr 1
  refine RingHom.ext fun x => ?_
  show TrivSqZeroExt.fst (dualMap β x) = β (TrivSqZeroExt.fst x)
  simp [dualMap]
end GlobalTheory.CompanionTheory.Ar.Flat.ExpChart.Coords
