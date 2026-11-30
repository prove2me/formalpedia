-- Prove2me | solution 1 for PositivityTheory.HtPt.Htat.Lie.SmChart.base
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T10:20:17.029194+00:00
-- url     : https://prove2.me/submissions/95100411-9a1c-4e74-bd71-f3a05e19dc3c

import Mathlib
import Definitions.hex_1e.hex_d0.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_LieModel
import Definitions.hex_86.hex_d4.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LieModelFiniteProjectiveBis
import Definitions.hex_f6.hex_0f.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_SmoothGroupTangentLiftStatement
import Definitions.hex_da.hex_87.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_HtatLieA
import Definitions.hex_57.hex_0c.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_HtatLieB
import Definitions.hex_ec.hex_52.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_HtatLie
import Theorems.hex_94.hex_c3.Thm_PositivityTheory_HtPt_Htat_Lie_unit_away
import Theorems.hex_be.hex_18.Thm_PositivityTheory_HtPt_Htat_Lie_pt_eq
import Theorems.hex_53.hex_4f.Thm_CoverDenseAlt_one_left
import Theorems.hex_7a.hex_e4.Thm_GlobalTheory_CompanionTheory_Ar_ChartDer_one_left
import Theorems.hex_5d.hex_00.Thm_P2M_GlobalTheory_CompanionTheory_Ar_LieFin_spMap_comp__97dcc47fb3a7
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_e8.hex_0e.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_pt_eq


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry TensorProduct
open ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.LieFin
noncomputable section
open PositivityTheory PositivityTheory.HtPt PositivityTheory.HtPt.Htat
open PositivityTheory.HtPt.Htat.Lie
variable {S : Scheme.{0}} {G : Over S} [GrpObj G]
namespace PositivityTheory.HtPt.Htat.Lie
namespace SmChart
theorem _root_.solution {R R' : Type} [CommRing R] [CommRing R'] [Algebra R R'] {x : Sp R ⟶ S} {f : R}
    (h : SmChart G x f) : SmChart G (spMap (algebraMap R R') ≫ x) (algebraMap R R' f) := by
  obtain ⟨U, V, hU, hV, hUV, hsm, u, hu⟩ := h
  let κ : Localization.Away f →+* Localization.Away (algebraMap R R' f) :=
    IsLocalization.Away.lift f (unit_away (R' := R') f)
  have hκ : κ.comp (algebraMap R _) = algebraMap R _ := IsLocalization.Away.lift_comp f _
  refine ⟨U, V, hU, hV, hUV, hsm, κ.comp u, ?_⟩
  rw [ChartDer.one_left] at hu ⊢
  simp only [Over.mk_hom] at hu ⊢
  have e := pt_eq x (algebraMap R R' f)
  rw [← hκ, ← spMap_comp'] at e
  rw [← spMap_comp' u κ, Category.assoc (spMap κ), ← hu]
  refine (congrArg (· ≫ η[G].left) e.symm).trans ?_
  simp only [Category.assoc]
end SmChart
end PositivityTheory.HtPt.Htat.Lie
