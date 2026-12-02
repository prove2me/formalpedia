-- Prove2me | solution 1 for DynPrincipalAgent.HJB.theorem_7_1_Lbar_boundary
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-01T15:24:06.25356+00:00
-- url     : https://prove2.me/submissions/acf339e0-7b82-4003-91f8-2476482edc35

import Theorems.hex_20.hex_d5.Thm_DynPrincipalAgent_HJB_theorem_7_1_Lbar_value
import Theorems.hex_38.hex_e2.Thm_DynPrincipalAgent_HJB_theorem_7_1_growth_lower

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal
open Peng1990.SMP

open DynPrincipalAgent.HJB in
theorem solution {Θ : Type} [MeasurableSpace Θ] (M : Model Θ) (θ : Θ) (hM : M.A22) {Ω : Type} [MeasurableSpace Ω] (S : Setting Ω)
    (hIh : Measurable fun s : ℝ => M.Ih θ s 0) (t : ℝ≥0) (ht : t < M.T) :
    sSup {v : ℝ | ∃ η Z I : ℝ≥0 → Ω → ℝ, M.InA S θ t (M.Lbar θ t) η Z ∧
        IsItoIntegral (S.filt t) S.P M.T S.B (startAt t (M.alpha (fun _ _ => θ) Z)) I ∧
        v = ∫ ω, (∫ r in Icc (t : ℝ) M.T, (M.Ih θ r (Z r.toNNReal ω) - η r.toNNReal ω))
          ∂(M.girsanov S t (M.alpha (fun _ _ => θ) Z) I)} = -M.C₀ * ((M.T : ℝ) - t) := by
  have hset : {v : ℝ | ∃ η Z I : ℝ≥0 → Ω → ℝ, M.InA S θ t (M.Lbar θ t) η Z ∧
        IsItoIntegral (S.filt t) S.P M.T S.B (startAt t (M.alpha (fun _ _ => θ) Z)) I ∧
        v = ∫ ω, (∫ r in Icc (t : ℝ) M.T, (M.Ih θ r (Z r.toNNReal ω) - η r.toNNReal ω))
          ∂(M.girsanov S t (M.alpha (fun _ _ => θ) Z) I)} = {-M.C₀ * ((M.T : ℝ) - t)} := by
    refine (Set.eq_singleton_iff_nonempty_unique_mem).2 ⟨?_, ?_⟩
    · obtain ⟨η, Z, I, hA, hI, _⟩ :=
        DynPrincipalAgent.HJB.theorem_7_1_growth_lower M θ hM S hIh t ht (M.Lbar θ t) le_rfl
      exact ⟨_, η, Z, I, hA, hI, rfl⟩
    · rintro v ⟨η, Z, I, hA, hI, rfl⟩
      exact DynPrincipalAgent.HJB.theorem_7_1_Lbar_value M θ hM S t ht η Z hA I hI
  rw [hset, csSup_singleton]
