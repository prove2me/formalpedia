-- Prove2me | solution 1 for RootFieldNumerics.degFl_Sh_Tot_linear_and_degFl_eq_zero_off_dim
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T00:25:58.409807+00:00
-- url     : https://prove2.me/submissions/a72c36cb-b39e-490f-bf13-09d188fc6656

import Mathlib
import Definitions.hex_3c.hex_a3.Def_Development_AutomorphicSpectrum_Definitions_DivisibilityTowers_CompactGapsGE
import Definitions.hex_d7.hex_bf.Def_Formalism_DegreeFormula_PointDegree_PowSum
import Definitions.hex_b1.hex_72.Def_Development_WeilBound_CoreStatements_FlagImmersions_FlagDegreeLinearFunctionals
import Theorems.hex_46.hex_6e.Thm_RootFieldNumerics_pa_degFlL_apply
import Theorems.hex_a5.hex_64.Thm_Formalism_DegreeFormula_PPowSum_degFlHomog


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Filter Topology GlobalTheory.CompanionTheory.Ar.Top
open RootFieldNumerics
namespace RootFieldNumerics
theorem _root_.solution : ∀ (Ψ : Type) [Fintype Ψ] [DecidableEq Ψ] (N : ℕ), (∃ Φ : RP Ψ N →ₗ[ℝ] ℝ, ∀ F, Φ F = degFl F) ∧ (∀ (j : ℕ) (τ : Ψ), ∃ Φ : RP Ψ N →ₗ[ℝ] ℝ, ∀ F, Φ F = Sh j τ F) ∧ (∀ τ : Ψ, ∃ Φ : RP Ψ N →ₗ[ℝ] ℝ, ∀ F, Φ F = Tot τ F) ∧ ∀ (d : ℕ) (F : RP Ψ N), F.IsHomogeneous d → d ≠ dimFl Ψ N → degFl F = 0 := by
  intro Ψ _ _ N
  refine ⟨⟨pa_degFlL Ψ N, fun F => pa_degFlL_apply F⟩, ?_, ?_, ?_⟩
  · intro j τ
    refine ⟨(pa_degFlL Ψ N).comp (∑ i ∈ Finset.univ.filter (fun i : Fin N => (i : ℕ) < j),
      ((pderiv (τ, i) : Derivation ℝ (RP Ψ N) (RP Ψ N)) : RP Ψ N →ₗ[ℝ] RP Ψ N)), fun F => ?_⟩
    rw [LinearMap.comp_apply, pa_degFlL_apply, LinearMap.sum_apply]
    rfl
  · intro τ
    refine ⟨(pa_degFlL Ψ N).comp (∑ i : Fin N,
      ((pderiv (τ, i) : Derivation ℝ (RP Ψ N) (RP Ψ N)) : RP Ψ N →ₗ[ℝ] RP Ψ N)), fun F => ?_⟩
    rw [LinearMap.comp_apply, pa_degFlL_apply, LinearMap.sum_apply]
    rfl
  · intro d F hF hd
    exact Formalism.DegreeFormula.PPowSum.degFlHomog Ψ N d F hF hd
end RootFieldNumerics
