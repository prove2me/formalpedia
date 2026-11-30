-- Prove2me | solution 1 for GroundTheory.Automorphic.Sobolev.exists_coef_bound
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T13:44:37.935062+00:00
-- url     : https://prove2.me/submissions/2e730b50-eb03-4678-9880-cc89cba94387

import Mathlib
import Definitions.hex_1e.hex_cb.Def_GroundTheory_AutomorphicForms_PartialDifferential_AnalyticHypoSeries
import Definitions.hex_42.hex_24.Def_GroundTheory_AutomorphicForms_PartialDifferential_AnalyticHypoStep
import Definitions.hex_ca.hex_87.Def_GroundTheory_AutomorphicForms_PartialDifferential_AnalyticHypoGarding
import Definitions.hex_97.hex_39.Def_GroundTheory_AutomorphicForms_PartialDifferential_AnalyticHypoelliptic
import Theorems.hex_b9.hex_5f.Thm_GroundTheory_Automorphic_Sobolev_exists_norm_iteratedFDeriv_le_of_analyticAt


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Automorphic GroundTheory.Automorphic.Sobolev
open MeasureTheory Finset
open scoped ContDiff
noncomputable section
variable {n : ℕ}
namespace GroundTheory.Automorphic.Sobolev
theorem _root_.solution {A : Finset (Fin n → ℕ)}
    {a : (Fin n → ℕ) → EuclideanSpace ℝ (Fin n) → ℂ} {x₀ : EuclideanSpace ℝ (Fin n)}
    (ha : ∀ α ∈ A, AnalyticAt ℝ (a α) x₀) :
    ∃ ρ > 0, ∃ C M : ℝ, 0 ≤ C ∧ 0 ≤ M ∧ ∀ α ∈ A, ∀ y ∈ Metric.ball x₀ ρ, ∀ k : ℕ,
      ‖iteratedFDeriv ℝ k (a α) y‖ ≤ C * M ^ k * k.factorial := by
  classical
  have h := fun α (hα : α ∈ A) ↦ exists_norm_iteratedFDeriv_le_of_analyticAt (ha α hα)
  choose! r hr C M hC hM hb using h
  have hev : ∀ᶠ y in nhds x₀, ∀ α ∈ A, y ∈ Metric.ball x₀ (r α) :=
    (Filter.eventually_all_finset A).2 fun α hα ↦ Metric.ball_mem_nhds x₀ (hr α hα)
  obtain ⟨ρ, hρ, hρb⟩ := Metric.eventually_nhds_iff_ball.1 hev
  refine ⟨ρ, hρ, ∑ α ∈ A, C α, ∑ α ∈ A, M α, Finset.sum_nonneg fun α hα ↦ hC α hα,
    Finset.sum_nonneg fun α hα ↦ hM α hα, fun α hα y hy k ↦ ?_⟩
  have h1 : C α ≤ ∑ β ∈ A, C β := Finset.single_le_sum (fun β hβ ↦ hC β hβ) hα
  have h2 : M α ≤ ∑ β ∈ A, M β := Finset.single_le_sum (fun β hβ ↦ hM β hβ) hα
  have hC0 := hC α hα
  have hM0 := hM α hα
  have hS0 : 0 ≤ ∑ β ∈ A, C β := le_trans hC0 h1
  calc ‖iteratedFDeriv ℝ k (a α) y‖ ≤ C α * M α ^ k * k.factorial :=
        hb α hα y (hρb y hy α hα) k
    _ ≤ (∑ β ∈ A, C β) * (∑ β ∈ A, M β) ^ k * k.factorial := by gcongr
end GroundTheory.Automorphic.Sobolev
