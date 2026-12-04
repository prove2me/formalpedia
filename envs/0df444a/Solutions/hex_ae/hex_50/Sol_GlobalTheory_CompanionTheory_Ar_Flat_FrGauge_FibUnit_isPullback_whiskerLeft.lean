-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Flat.FrGauge.FibUnit.isPullback_whiskerLeft
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T02:17:57.205588+00:00
-- url     : https://prove2.me/submissions/8086dee4-95ca-4ad1-a279-fdf5a2b5c759

import Mathlib
import Definitions.hex_42.hex_4d.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_SqMap
import Definitions.hex_1b.hex_2b.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ProperHasPowerFns
import Definitions.hex_51.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsNormalisedGen
import Definitions.hex_5e.hex_54.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_ExistsAppTopEqOfEffectiveEpi
import Definitions.hex_b5.hex_35.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_SABBaseChangeSt
import Definitions.hex_d4.hex_23.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_UnitTrivialOnBothAxes
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_8b.hex_1d.Thm_P2M_GlobalTheory_pic_groupAlgebra_of_isIntegrallyClosed__4f9bdb8fe068


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Flat GlobalTheory.CompanionTheory.Ar.Flat.FrGauge GlobalTheory.CompanionTheory.Ar.Flat.FrGauge.FibUnit
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Crv GlobalTheory.CompanionTheory.Ar.Conj GlobalTheory.CompanionTheory.Ar.Flat GlobalTheory.CompanionTheory.Ar.Fl Formalism.L2.Pj GlobalTheory.CompanionTheory.Ar.Flat.FrGauge
open ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ (PS Pt ev pt comp1)
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
variable {S : Scheme.{0}}
variable {X Y : Over S} (f : X ⟶ Y) (Z : Over S)
namespace GlobalTheory.CompanionTheory.Ar.Flat.FrGauge.FibUnit
theorem _root_.solution :
    IsPullback (Z ◁ f).left (snd Z X).left (snd Z Y).left f.left := by
  have h1 : IsPullback (fst Z Y).left (snd Z Y).left Z.hom Y.hom := IsPullback.of_hasPullback _ _
  have h2 : IsPullback (fst Z X).left (snd Z X).left Z.hom X.hom := IsPullback.of_hasPullback _ _
  have e1 : (Z ◁ f).left ≫ (fst Z Y).left = (fst Z X).left := by
    rw [← Over.comp_left, whiskerLeft_fst]
  have e2 : (Z ◁ f).left ≫ (snd Z Y).left = (snd Z X).left ≫ f.left := by
    rw [← Over.comp_left, whiskerLeft_snd, Over.comp_left]
  refine IsPullback.of_right (t := h1) ?_ e2
  rw [e1, Over.w f]
  exact h2
end GlobalTheory.CompanionTheory.Ar.Flat.FrGauge.FibUnit
