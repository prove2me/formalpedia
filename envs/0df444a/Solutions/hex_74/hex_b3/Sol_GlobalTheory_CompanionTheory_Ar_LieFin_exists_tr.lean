-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.LieFin.exists_tr
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T09:31:16.589231+00:00
-- url     : https://prove2.me/submissions/f2d72568-1201-44a0-8ef5-361eca8ffd7e

import Mathlib
import Definitions.hex_37.hex_24.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_EigLat
import Definitions.hex_8d.hex_19.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsCocharLie
import Definitions.hex_9c.hex_28.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsGrpPullback
import Definitions.hex_7c.hex_c0.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LieChart
import Definitions.hex_22.hex_0f.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LieModelExistsUniqueSemilinearStatement
import Definitions.hex_62.hex_7d.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LocalizationSheafGlueModulesStatement
import Definitions.hex_f9.hex_40.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ProjectiveModulesGlueCoverStatement
import Definitions.hex_ce.hex_9b.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LocalizedModuleBaseChangeStatement
import Definitions.hex_4e.hex_0b.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_DualModuleFiniteProjectiveStatement
import Definitions.hex_ff.hex_9d.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_DualNumberPointsGlueStatement
import Definitions.hex_86.hex_d4.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LieModelFiniteProjectiveBis
import Theorems.hex_fb.hex_84.Thm_GlobalTheory_T_lie_model_existsUnique_semilinear


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CompanionTheory.Ar
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.LieFin
variable {S : Scheme.{0}} {G : Over S} [GrpObj G]
namespace GlobalTheory.CompanionTheory.Ar.LieFin
theorem _root_.solution {A B : Type} [CommRing A] [CommRing B] (a : Sp A ⟶ S) (b : Sp B ⟶ S) (c : A →+* B)
    (h : spMap c ≫ a = b) {E E' : Type} [AddCommGroup E] [AddCommGroup E'] [Module A E] [Module B E']
    (M : LieModel G a E) (M' : LieModel G b E') :
    ∃ j : E →ₛₗ[c] E', ∀ e, (M'.pt (j e)).left = spMap (dualMap c) ≫ (M.pt e).left := by
  subst h
  obtain ⟨j, hj, -⟩ := GlobalTheory.T.lie_model_existsUnique_semilinear S G A B c a E E' M M'
  refine ⟨j, fun e => ?_⟩
  have := hj e
  simpa [LieModel.Lifts] using this
end GlobalTheory.CompanionTheory.Ar.LieFin
