-- Prove2me | solution 1 for GlobalTheory.T.alternating_form_hermitian_descent
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-02T17:36:32.332522+00:00
-- url     : https://prove2.me/submissions/4cf71260-d678-4a7c-819d-54a045c45289

import Mathlib
import Definitions.hex_5f.hex_f2.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_AlternatingFormHermitianDescent
import Mathlib
import Definitions.hex_ff.hex_5a.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_GroupDict
import Definitions.hex_88.hex_9c.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsSheetCover
import Definitions.hex_98.hex_00.Def_GroundTheory_HeightsAndTheta_Heights_FiniteCovolume_StatementsProved
import Definitions.hex_eb.hex_2d.Def_GroundTheory_HeightsAndTheta_Heights_CountingLowerBound_Assembly
import Definitions.hex_ef.hex_6e.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_IntEmbInjective
import Definitions.hex_b7.hex_47.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_BlockGLSupportedMemMirabolicSupported
import Definitions.hex_62.hex_6a.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_AlternatingFormHermitianDescentStatement
import Theorems.hex_1f.hex_51.Thm_GlobalTheory_CompanionTheory_Ar_Cusp_Dict_LatBil_exists_rat_bilin


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix MeasureTheory Filter Topology GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor GroundTheory.Heights₂.Heights.FiniteCovolume GroundTheory.Automorphic GlobalTheory.CompanionTheory.Ar.Cusp.Dict
open scoped ENNReal InnerProductSpace
open scoped ComplexOrder
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (Λ : Type) [AddCommGroup Λ] [Module (𝓞 E) Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ] (N : ℕ) (e : Λ →+ (Fin N → E)), Function.Injective e → (∀ (a : 𝓞 E) x, e (a • x) = (a : E) • e x) → (∀ v : Fin N → E, ∃ (k : ℕ) (x : Λ), k ≠ 0 ∧ e x = k • v) → ∀ form : Λ →ₗ[ℤ] Λ →ₗ[ℤ] ℤ, (∀ x, form x x = 0) → Function.Bijective form → (∀ a a' : 𝓞 E, (a' : E) = IsCMField.complexConj E (a : E) → ∀ x y, form (a • x) y = form x (a' • y)) → ∃ B : LinearMap.BilinForm ℚ (Fin N → E), (∀ x y, B (e x) (e y) = ((form x y : ℤ) : ℚ)) ∧ (∀ (a : E) u v, B (a • u) v = B u (IsCMField.complexConj E a • v)) ∧ (∀ u v, B u v = - B v u) ∧ ∀ u, (∀ v, B v u = 0) → u = 0 := by
  first | exact @GlobalTheory.CompanionTheory.Ar.Cusp.Dict.LatBil.exists_rat_bilin | exact GlobalTheory.CompanionTheory.Ar.Cusp.Dict.LatBil.exists_rat_bilin | (intros; apply GlobalTheory.CompanionTheory.Ar.Cusp.Dict.LatBil.exists_rat_bilin <;> assumption)
end _root_.GlobalTheory.T
