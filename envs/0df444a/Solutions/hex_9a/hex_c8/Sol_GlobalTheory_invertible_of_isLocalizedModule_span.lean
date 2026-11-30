-- Prove2me | solution 1 for GlobalTheory.invertible_of_isLocalizedModule_span
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T13:41:09.145653+00:00
-- url     : https://prove2.me/submissions/53e65f4a-515a-4ade-9289-91d94df2d7d3

import Mathlib
import Definitions.hex_d7.hex_29.Def_Development_AbelianVarietyTheory_Definitions_QuasicoherentCohomology_BijectiveSmulChartSec
import Definitions.hex_b7.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_IsQuasicoherentOfForallExistsAffine
import Definitions.hex_0d.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_ExistsUnitSmulEqOfBijectiveToSpanSingleton
import Definitions.hex_30.hex_d3.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsCompletedStrictHens
import Definitions.hex_35.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_ExistsIsGenOfUniqueFactorizationMonoid
import Theorems.hex_5e.hex_69.Thm_GlobalTheory_Descent_freeIso_hom
import Theorems.hex_f3.hex_c6.Thm_GlobalTheory_QCoh_germLinear_apply
import Theorems.hex_7d.hex_4e.Thm_GlobalTheory_QCoh_resBasicOpen_apply
import Theorems.hex_1b.hex_0a.Thm_GlobalTheory_QCoh_resLinear_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.Descent.freeIso_hom
attribute [local simp] GlobalTheory.QCoh.germLinear_apply
attribute [local simp] GlobalTheory.QCoh.resBasicOpen_apply
attribute [local simp] GlobalTheory.QCoh.resLinear_apply



set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite TensorProduct
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory
namespace GlobalTheory
theorem _root_.solution {A M : Type*} [CommRing A] [AddCommGroup M]
    [Module A M] (s : Set A) (hs : Ideal.span s = ⊤) (B : s → Type*) [∀ r, CommRing (B r)]
    [∀ r, Algebra A (B r)] [∀ r : s, IsLocalization.Away r.1 (B r)] (N : s → Type*)
    [∀ r, AddCommGroup (N r)] [∀ r, Module A (N r)] [∀ r, Module (B r) (N r)]
    [∀ r, IsScalarTower A (B r) (N r)] (j : ∀ r, M →ₗ[A] N r)
    [∀ r : s, IsLocalizedModule.Away r.1 (j r)] (h : ∀ r, Module.Invertible (B r) (N r)) :
    Module.Invertible A M := by
  have : Module.FinitePresentation A M :=
    Module.FinitePresentation.of_localizationSpan' s hs (Rₚ := B) j fun r =>
      Module.finitePresentation_of_projective _ _
  let d (r : s) : Module.Dual A M →ₗ[A] Module.Dual (B r) (N r) :=
    IsLocalizedModule.mapExtendScalars (.powers r.1) (j r) (Algebra.linearMap A (B r)) (B r)
  have hd (r : s) : IsLocalizedModule (.powers r.1) (d r) := inferInstance
  have hd' (r : s) (ξ : Module.Dual A M) (m : M) : d r ξ (j r m) = algebraMap A (B r) (ξ m) :=
    IsLocalizedModule.map_apply (.powers r.1) (j r) (Algebra.linearMap A (B r)) ξ m
  let e (r : s) : Module.Dual (B r) (N r) ⊗[A] N r ≃ₗ[A] B r :=
    ((IsLocalization.moduleTensorEquiv (.powers r.1) (B r) _ _).symm ≪≫ₗ
      Module.Invertible.linearEquiv (B r) (N r)).restrictScalars A
  have he (r : s) (ξ : Module.Dual (B r) (N r)) (n : N r) : e r (ξ ⊗ₜ n) = ξ n := by
    simp [e, IsLocalization.moduleTensorEquiv, Module.Invertible.linearEquiv,
      TensorProduct.equivOfCompatibleSMul]
  refine ⟨bijective_of_isLocalized_span s hs _ (fun r => TensorProduct.map (d r) (j r)) B
    (fun r => Algebra.linearMap A (B r)) _ fun r => ?_⟩
  have : IsLocalizedModule.map (.powers r.1) (TensorProduct.map (d r) (j r))
      (Algebra.linearMap A (B r)) (contractLeft A M) = (e r).toLinearMap := by
    refine IsLocalizedModule.linearMap_ext (.powers r.1) (TensorProduct.map (d r) (j r))
      (Algebra.linearMap A (B r)) ?_
    rw [IsLocalizedModule.map_comp]
    ext ξ m
    simp [he, hd']
  rw [this]
  exact (e r).bijective
end GlobalTheory
