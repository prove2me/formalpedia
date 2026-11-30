-- Prove2me | solution 1 for GlobalTheory.ActSpread.ext_of_dense
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T08:41:58.61182+00:00
-- url     : https://prove2.me/submissions/aa147991-9ba2-48d7-b1a0-09144fc17647

import Mathlib
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_e0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsHolPeriods
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_e7.hex_35.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_SabPull
import Definitions.hex_2a.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsLiftClosedImmersionOfDense
import Definitions.hex_02.hex_27.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_IsReducedAlgebraOfSmoothOfIsNoetherianRing
import Definitions.hex_7d.hex_76.Def_Development_AbelianVarietyTheory_Definitions_ShimuraVarieties_PowObjGeometricallyConnected
import Definitions.hex_9b.hex_83.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_OActSpreadFromDenseFibresAbelianScheme
import Theorems.hex_89.hex_89.Thm_GlobalTheory_Serre_IsTensor_ofRetract_tmul
import Theorems.hex_b6.hex_97.Thm_GlobalTheory_dense_fibres_ext
import Theorems.hex_ba.hex_02.Thm_GlobalTheory_isReduced_of_smooth_of_isReduced
import Theorems.hex_90.hex_70.Thm_GlobalTheory_restrictPoints_val
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.Serre.IsTensor.ofRetract_tmul
attribute [local simp] GlobalTheory.restrictPoints_val



set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj TensorProduct
open GlobalTheory GlobalTheory.ActSpread
variable {O : Type} [CommRing O] {S : Scheme.{0}} {A : Over S} [GrpObj A]
omit [GrpObj A]
namespace GlobalTheory.ActSpread
theorem _root_.solution [IsReduced S] [Smooth A.hom] [IsSeparated A.hom] (f g : A ⟶ A) (D : Set S) (hD : Dense D)
    (H : ∀ p ∈ D, ∃ (T P : Scheme.{0}) (x : T ⟶ S) (q : P ⟶ T) (φ : P ⟶ A.left), p ∈ Set.range x ∧
      IsPullback φ q A.hom x ∧ φ ≫ f.left = φ ≫ g.left) : f = g := by
  have hred : IsReduced A.left := GlobalTheory.isReduced_of_smooth_of_isReduced A.hom
  have hw : f.left ≫ A.hom = g.left ≫ A.hom := by rw [Over.w f, Over.w g]
  obtain ⟨-, -, H3⟩ := GlobalTheory.dense_fibres_ext A.left S A.hom D hD
  have hin : ∀ y : A.left, A.hom y ∈ D → pullback.lift f.left g.left hw y ∈ Set.range (pullback.diagonal A.hom) := by
    intro y hy
    obtain ⟨T, P, x, q, φ, ⟨t, ht⟩, hpb, hφ⟩ := H _ hy
    have key : φ ≫ pullback.lift f.left g.left hw = (φ ≫ f.left) ≫ pullback.diagonal A.hom := by
      apply pullback.hom_ext <;>
        simp only [Category.assoc, pullback.lift_fst, pullback.lift_snd, pullback.diagonal_fst,
          pullback.diagonal_snd, Category.comp_id, hφ]
    have hy' : y ∈ Set.range (pullback.fst A.hom x) := by
      rw [Scheme.Pullback.range_fst]
      exact ⟨t, ht⟩
    obtain ⟨z, hz⟩ := hy'
    have hinv : hpb.isoPullback.inv ≫ φ = pullback.fst A.hom x := by
      exact hpb.isoPullback_inv_fst
    refine ⟨(φ ≫ f.left) (hpb.isoPullback.inv z), ?_⟩
    rw [← Scheme.Hom.comp_apply, ← key, Scheme.Hom.comp_apply, ← hz, ← hinv, Scheme.Hom.comp_apply]
  obtain ⟨e, he⟩ := H3 _ _ (pullback.diagonal A.hom) (pullback.lift f.left g.left hw) hin
  have e1 := congrArg (· ≫ pullback.fst A.hom A.hom) he
  have e2 := congrArg (· ≫ pullback.snd A.hom A.hom) he
  simp only [Category.assoc, pullback.diagonal_fst, pullback.diagonal_snd, Category.comp_id,
    pullback.lift_fst, pullback.lift_snd] at e1 e2
  ext1
  rw [← e1, ← e2]
end GlobalTheory.ActSpread
