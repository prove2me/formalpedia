-- Prove2me | solution 1 for PositivityTheory.Xgn.GermSystem.Bc.tan_bc
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T13:33:42.456692+00:00
-- url     : https://prove2.me/submissions/76039cd4-38cb-498a-b263-715408e65519

import Definitions.hex_f5.hex_30.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_ToFirst
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_79.hex_e1.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_GermDJet
import Definitions.hex_05.hex_8a.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_HtatLieBc
import Definitions.hex_2b.hex_9b.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsLieModel
import Definitions.hex_cc.hex_5e.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_ChartJetTrD
import Definitions.hex_0f.hex_30.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_FBMapPf
import Definitions.hex_7e.hex_fe.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_FBIdLB
import Definitions.hex_c7.hex_08.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ValCalc
import Definitions.hex_7d.hex_44.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_CompListProd

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.Xgn PositivityTheory.Xgn.GermSystem PositivityTheory.Xgn.GermSystem.Bc
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj Formalism.MainNotions.ModuliIntegralCharts.H1 GlobalTheory.CompanionTheory.Ar.Crv GlobalTheory.CompanionTheory.Ar.Conj
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open Formalism.MainNotions.ModuliIntegralCharts.H1.GermD Formalism.MainNotions.ModuliIntegralCharts.H1.JetTr
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {X0 : Scheme.{0}} (t : SAB H X0)
variable {S S₂ : Type} [CommRing S] [CommRing S₂] (f : S →+* S₂) (x : Sp S ⟶ X0)
namespace PositivityTheory.Xgn.GermSystem.Bc
theorem _root_.solution {v : Sp (DualNumber S) ⟶ t.G.left} (h : IsTanAtG t x v) :
    IsTanAtG t (spMap f ≫ x) (spMap (GlobalTheory.CompanionTheory.Ar.dualMap f) ≫ v) := by
  refine ⟨?_, ?_⟩
  · rw [Category.assoc, h.1]
    exact Over.w (epsBC f x)
  · have e : spMap (TrivSqZeroExt.fstHom S₂ S₂ S₂).toRingHom ≫ spMap (GlobalTheory.CompanionTheory.Ar.dualMap f) =
        spMap f ≫ spMap (TrivSqZeroExt.fstHom S S S).toRingHom := by
      rw [spMap_cp, spMap_cp]
      congr 1
      refine RingHom.ext fun s => ?_
      simp [GlobalTheory.CompanionTheory.Ar.dualMap]
    rw [← Category.assoc, e, Category.assoc, h.2]
    exact congrArg (fun q => q.left)
      (MonObj.comp_one (M := t.G) (Over.homMk (spMap f) rfl : Over.mk (spMap f ≫ x) ⟶ Over.mk x))
end PositivityTheory.Xgn.GermSystem.Bc
