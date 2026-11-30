-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.ChartFin.secVal_spec
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T10:09:57.400568+00:00
-- url     : https://prove2.me/submissions/564681c4-213d-40fa-95d0-f1cba125a68c

import Mathlib
import Definitions.hex_4b.hex_be.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_GlueApplyOfNotInFibre
import Definitions.hex_0c.hex_c7.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsGenericFlag
import Definitions.hex_c5.hex_e1.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_LatNormGrLatNeZeroOfSpan
import Definitions.hex_30.hex_d3.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsCompletedStrictHens
import Definitions.hex_85.hex_48.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_DominatingModelChartCompat
import Theorems.hex_aa.hex_d9.Thm_GlobalTheory_CompanionTheory_Ar_ChartFin_secVal_congr

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.ChartFin
open AlgebraicGeometry CategoryTheory GlobalTheory.CompanionTheory.Ar NumberField TopologicalSpace
variable {X X' : Scheme.{0}} {Ω Ω' : Type} [Field Ω] [Field Ω']
set_option backward.isDefEq.respectTransparency false
namespace GlobalTheory.CompanionTheory.Ar.ChartFin
theorem _root_.solution (ξ : Spec (CommRingCat.of Ω) ⟶ X) (i : Ω →+* Ω') (U : X.Opens)
    (h : genPt (Spec.map (CommRingCat.ofHom i) ≫ ξ) ∈ U) (h' : genPt ξ ∈ U) (s : Γ(X, U)) :
    secVal (Spec.map (CommRingCat.ofHom i) ≫ ξ) U h s = i (secVal ξ U h' s) := by
  have : IsLocalHom (Scheme.stalkClosedPointTo ξ ≫ CommRingCat.ofHom i).hom := by
    refine ⟨fun a ha => ?_⟩
    have h1 : IsUnit ((Scheme.stalkClosedPointTo ξ).hom a) := by
      rw [isUnit_iff_ne_zero]
      intro h0
      have : (Scheme.stalkClosedPointTo ξ ≫ CommRingCat.ofHom i).hom a = 0 := by
        change i ((Scheme.stalkClosedPointTo ξ).hom a) = 0
        rw [h0, map_zero]
      rw [this] at ha
      exact not_isUnit_zero ha
    exact isUnit_of_map_unit (Scheme.stalkClosedPointTo ξ).hom a h1
  have e0 : Spec.map (Scheme.stalkClosedPointTo ξ) ≫ X.fromSpecStalk (genPt ξ) = ξ :=
    Scheme.Spec_stalkClosedPointTo_fromSpecStalk ξ
  have e : Spec.map (CommRingCat.ofHom i) ≫ ξ =
      Spec.map (Scheme.stalkClosedPointTo ξ ≫ CommRingCat.ofHom i) ≫ X.fromSpecStalk (genPt ξ) := by
    conv_lhs => rw [← e0]
    rw [Spec.map_comp, Category.assoc]
  have h2 : genPt (Spec.map (Scheme.stalkClosedPointTo ξ ≫ CommRingCat.ofHom i) ≫ X.fromSpecStalk (genPt ξ)) ∈ U :=
    e ▸ h
  rw [secVal_congr e U h h2]
  have e3 := Scheme.germ_stalkClosedPointTo_Spec_fromSpecStalk
    (Scheme.stalkClosedPointTo ξ ≫ CommRingCat.ofHom i) U h2
  exact congrArg (fun φ => φ.hom s) e3
end GlobalTheory.CompanionTheory.Ar.ChartFin
