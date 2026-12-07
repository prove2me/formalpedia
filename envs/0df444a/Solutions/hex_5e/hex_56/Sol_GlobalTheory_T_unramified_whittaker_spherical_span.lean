-- Prove2me | solution 1 for GlobalTheory.T.unramified_whittaker_spherical_span
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T20:09:43.658888+00:00
-- url     : https://prove2.me/submissions/f5bfd832-427f-469c-9139-704641b13f9d

import Mathlib
import Definitions.hex_09.hex_30.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnramifiedWhittakerSphericalSpan
import Mathlib
import Definitions.hex_cb.hex_cd.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_KFiniteThetaLifts_RationalPrimesBelowPlaces
import Definitions.hex_18.hex_20.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnramifiedWhittakerSphericalSpanStatement
import Theorems.hex_35.hex_68.Thm_GlobalTheory_CompanionTheory_SphericalSpan_eq_mul_sphericalWhittaker


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Matrix Filter Topology
open GroundTheory.Global GroundTheory.LocalField GroundTheory.Automorphic GroundTheory.Automorphic.AutomorphicForm
open GroundTheory.Automorphic.GodementSection (localChar)
open GroundTheory.Global.AdicLiesOver
open Ad3 Ad3.K Ad3.K.QuadraticBaseChangeGL3
open scoped NumberField.AdeleRing ValuativeRel
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (F : Type) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] (n : ℕ) (ψ₀ : AddChar F ℂ), (∀ x ∈ 𝒪[F], ψ₀ x = 1) → (∃ x : F, (GLnLocal.uniformizer F : F) * x ∈ 𝒪[F] ∧ ψ₀ x ≠ 1) → ∀ (z : Fin n → ℂˣ) (W : GL (Fin n) F → ℂ), W ∈ Submodule.span ℂ {f : GL (Fin n) F → ℂ | ∃ h : GL (Fin n) F, f = fun g => Spherical.sphericalWhittaker ψ₀ z (g * h)} → (∀ g, ∀ k ∈ GLnLocal.integralGL F n, W (g * k) = W g) → ∀ g, W g = W 1 * Spherical.sphericalWhittaker ψ₀ z g := by
  first | exact @GlobalTheory.CompanionTheory.SphericalSpan.eq_mul_sphericalWhittaker | exact GlobalTheory.CompanionTheory.SphericalSpan.eq_mul_sphericalWhittaker | (intros; apply GlobalTheory.CompanionTheory.SphericalSpan.eq_mul_sphericalWhittaker <;> assumption)
end _root_.GlobalTheory.T
