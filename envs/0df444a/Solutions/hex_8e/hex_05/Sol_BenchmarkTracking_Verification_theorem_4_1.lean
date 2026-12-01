-- Prove2me | solution 1 for BenchmarkTracking.Verification.theorem_4_1
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-01T05:26:22.61704+00:00
-- url     : https://prove2.me/submissions/3ec02dad-6bdb-46b5-b82c-dcea2c2d8b66
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Definitions.hex_a3.hex_69.Def_EthierKurtz_IsStandardBrownian
import Definitions.hex_5c.hex_90.Def_BenchmarkTracking_Verification_Model
import Definitions.hex_5a.hex_52.Def_BenchmarkTracking_Verification_Analysis
import Definitions.hex_71.hex_a4.Def_BenchmarkTracking_Verification_Representation
import Definitions.hex_0f.hex_f0.Def_BenchmarkTracking_Verification_PDE
import Definitions.hex_41.hex_d3.Def_BenchmarkTracking_Verification_Control
import Theorems.hex_ca.hex_dd.Thm_BenchmarkTracking_Verification_theorem_4_1_i
import Theorems.hex_b1.hex_89.Thm_BenchmarkTracking_Verification_theorem_4_1_ii_verification
import Theorems.hex_24.hex_31.Thm_BenchmarkTracking_Verification_theorem_4_1_ii_optimality

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

open BenchmarkTracking.Verification

theorem solution {d : ℕ} (M : Params d) (hM : M.Standing) (hZ : M.kappa2 < M.muZ)
    (hσB : M.sigmaB ≠ 0) :
    ∃ ρ₀ : ℝ, 0 < ρ₀ ∧ ∀ ρ : ℝ, ρ₀ < ρ →
      ∀ (Ω₀ : Type) [MeasurableSpace Ω₀] (P₀ : Measure Ω₀) [IsProbabilityMeasure P₀]
        (B : ℝ≥0 → Ω₀ → EuclideanSpace ℝ (Fin 3)), EthierKurtz.IsStandardBrownian P₀ B →
      -- (i) `u` of (4.1) is a classical solution of (4.2); the infimum is attained;
      -- `u_x > 0` and `u_xx < 0` (so the feedback (4.3) is well defined)
      ((∀ x h z : ℝ, 0 ≤ x → 0 ≤ h → 0 ≤ z →
          ∃ y ∈ Ioc 0 M.beta, ∀ y' ∈ Ioc 0 M.beta,
            uHat M ρ P₀ B y h z + y * x ≤ uHat M ρ P₀ B y' h z + y' * x) ∧
        IsClassicalSolHJB M ρ (uPrimal M ρ P₀ B) ∧
        ∀ x h z : ℝ, 0 ≤ x → 0 ≤ h → 0 ≤ z →
          0 < pd3₁ (uPrimal M ρ P₀ B) (Ici 0) x h z ∧
            pd3₁ (pd3₁ (uPrimal M ρ P₀ B) (Ici 0)) (Ici 0) x h z < 0) ∧
      -- (ii) verification inequality: `J(x, h, z; θ, c) ≤ u(x, h, z)` for every `(θ, c) ∈ 𝕌^r`
      (∀ (Ω : Type) (mΩ : MeasurableSpace Ω) (Pr : Measure Ω) (F : Filtration ℝ≥0 mΩ)
          (W : Ω → ℝ → Fin d → ℝ), IsControlBasis Pr F W →
        ∀ (θ : ℝ≥0 → Ω → (Fin d → ℝ)) (c : ℝ≥0 → Ω → ℝ) (J : Fin d → ℝ≥0 → Ω → ℝ),
          IsAdmissible M Pr F W θ c J →
          ∀ x h z : ℝ, 0 ≤ x → 0 ≤ h → 0 ≤ z →
            utilityTerm M ρ Pr c ≤
              (uPrimal M ρ P₀ B x h z : EReal) +
                (M.beta : EReal) * (costTerm M ρ Pr W θ c J x h z : EReal)) ∧
      -- (ii) optimality: (4.4) has a solution along which `(θ*, c*) ∈ 𝕌^r` attains `u`
      (∀ x h z : ℝ, 0 ≤ x → 0 ≤ h → 0 ≤ z →
        ∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (Pr : Measure Ω) (F : Filtration ℝ≥0 mΩ)
          (W : Ω → ℝ → Fin d → ℝ) (X : ℝ≥0 → Ω → ℝ) (J : Fin d → ℝ≥0 → Ω → ℝ),
          IsControlBasis Pr F W ∧
          IsFeedbackSolution M Pr F W (uPrimal M ρ P₀ B) x h z X J ∧
          costTerm M ρ Pr W (thetaProc M W (uPrimal M ρ P₀ B) h z X)
              (cProc M W (uPrimal M ρ P₀ B) h z X) J x h z < ∞ ∧
          utilityTerm M ρ Pr (cProc M W (uPrimal M ρ P₀ B) h z X) =
            (uPrimal M ρ P₀ B x h z : EReal) +
              (M.beta : EReal) *
                (costTerm M ρ Pr W (thetaProc M W (uPrimal M ρ P₀ B) h z X)
                  (cProc M W (uPrimal M ρ P₀ B) h z X) J x h z : EReal)) := by
  obtain ⟨ρ₁, hρ₁, hV⟩ := theorem_4_1_ii_verification M hM hZ hσB
  obtain ⟨ρ₂, hρ₂, hO⟩ := theorem_4_1_ii_optimality M hM hZ hσB
  have hp1 : M.p < 1 := hM.2.2.2.2.2.2.2.2.1
  have h1p : 0 < 1 - M.p := by linarith
  set c₀ : ℝ := M.alpha ^ 2 * |M.p| / (2 * (1 - M.p)) with hc₀
  have hc₀nn : 0 ≤ c₀ := by positivity
  refine ⟨max (max ρ₁ ρ₂) (c₀ + |M.muZ| + 1), by positivity, ?_⟩
  intro ρ hρ Ω₀ _ P₀ _ B hB
  have h1 : ρ₁ < ρ := lt_of_le_of_lt (le_trans (le_max_left _ _) (le_max_left _ _)) hρ
  have h2 : ρ₂ < ρ := lt_of_le_of_lt (le_trans (le_max_right _ _) (le_max_left _ _)) hρ
  have h3 : c₀ + |M.muZ| + 1 < ρ := lt_of_le_of_lt (le_max_right _ _) hρ
  have hρ0 : 0 < ρ := by linarith [abs_nonneg M.muZ]
  have hρZ : c₀ + M.muZ < ρ := by linarith [le_abs_self M.muZ]
  have hρp : M.alpha ^ 2 * M.p / (2 * (1 - M.p)) < ρ := by
    have : M.alpha ^ 2 * M.p / (2 * (1 - M.p)) ≤ c₀ := by
      rw [hc₀]
      apply div_le_div_of_nonneg_right _ (by positivity)
      exact mul_le_mul_of_nonneg_left (le_abs_self _) (sq_nonneg _)
    linarith [abs_nonneg M.muZ]
  exact ⟨theorem_4_1_i M hM ρ hρ0 hρp hZ hρZ hσB P₀ B hB, hV ρ h1 Ω₀ P₀ B hB,
    hO ρ h2 Ω₀ P₀ B hB⟩
