-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.ChartFin.secVal_comp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T10:09:55.692868+00:00
-- url     : https://prove2.me/submissions/4eba9fcd-582d-4760-a822-4042dd69cda0

import Mathlib
import Definitions.hex_4b.hex_be.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_GlueApplyOfNotInFibre
import Definitions.hex_0c.hex_c7.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsGenericFlag
import Definitions.hex_c5.hex_e1.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_LatNormGrLatNeZeroOfSpan
import Definitions.hex_30.hex_d3.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsCompletedStrictHens
import Definitions.hex_85.hex_48.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_DominatingModelChartCompat
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul



set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.ChartFin
open AlgebraicGeometry CategoryTheory GlobalTheory.CompanionTheory.Ar NumberField TopologicalSpace
variable {X X' : Scheme.{0}} {Ω Ω' : Type} [Field Ω] [Field Ω']
namespace GlobalTheory.CompanionTheory.Ar.ChartFin
theorem _root_.solution (ξ' : Spec (CommRingCat.of Ω') ⟶ X') (f : X' ⟶ X) (U : X.Opens)
    (h : genPt (ξ' ≫ f) ∈ U) (h' : genPt ξ' ∈ f ⁻¹ᵁ U) (s : Γ(X, U)) :
    secVal (ξ' ≫ f) U h s = secVal ξ' (f ⁻¹ᵁ U) h' (f.app U s) := by
  have e := f.germ_stalkMap U (genPt ξ') h'
  have e2 := Scheme.stalkClosedPointTo_comp ξ' f
  simp only [secVal]
  rw [e2]
  change ((X.presheaf.germ U (f (genPt ξ')) h' ≫ f.stalkMap (genPt ξ')) ≫ Scheme.stalkClosedPointTo ξ').hom s = _
  rw [e]
  rfl
end GlobalTheory.CompanionTheory.Ar.ChartFin
