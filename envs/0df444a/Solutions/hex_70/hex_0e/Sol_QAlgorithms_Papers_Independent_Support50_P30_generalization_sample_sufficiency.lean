-- Prove2me | solution 1 for QAlgorithms.Papers.Independent.Support50.P30.generalization_sample_sufficiency
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-17T21:29:12.161863+00:00
-- url     : https://prove2.me/submissions/4172d2b0-9b74-4f9a-b423-cb733053e8f1

import Theorems.hex_60.hex_80.Thm_QAlgorithms_Papers_Independent_Support50_P30_generalization_bound
import Definitions.hex_08.hex_c3.Def_QAlgorithms_Papers_Independent_Support50_P30
noncomputable section
open MeasureTheory QAlgorithms QAlgorithms.Papers.Independent.Support50.P30
open scoped ENNReal Matrix.Norms.L2Operator

theorem solution :
    ∃ C : ℝ, 0 < C ∧ ∀ (n M : ℕ), 2 ≤ n → 1 ≤ M →
    ∀ (epsilon deltaConf : ℝ), 0 < epsilon → epsilon < 1 →
      0 < deltaConf → deltaConf < 1 →
      C * (((n + 3).choose 3 : ℝ) + Real.log (1 / deltaConf)) / epsilon ^ 2 ≤ (M : ℝ) →
    ∀ (P : Measure (QnnDensity n)), IsProbabilityMeasure P →
    ∀ (a : QnnDensity n → ℝ), Measurable a → (∀ rho, |a rho| ≤ 1) →
    ∀ (O : QnnOperator n), O.IsHermitian → PermutationEquivariant O → specNorm O ≤ 1 →
      (Measure.pi (fun _ : Fin M => P)) (generalizationEvent P a O epsilon) ≥
        ENNReal.ofReal (1 - deltaConf) := by
  obtain ⟨C,hC,bound⟩ := generalization_bound
  refine ⟨2*C^2,by positivity,?_⟩
  intro n M hn hm e d he _ hd hd' h P hP a ma ha O ho hpo hnO
  have hM : (0:ℝ) < M := by exact_mod_cast (show 0 < M from hm)
  have hlog : 0 ≤ Real.log (1/d) := Real.log_nonneg ((le_div_iff₀ hd).mpr (by linarith))
  have step (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y)
      (hs : 2*C^2*(x+y)/e^2 ≤ (M:ℝ)) :
      C*(Real.sqrt (x/M) + Real.sqrt (y/M)) ≤ e := by
    have hu := Real.sq_sqrt (div_nonneg hx hM.le)
    have hv := Real.sq_sqrt (div_nonneg hy hM.le)
    apply (sq_le_sq₀ (by positivity) he.le).mp
    calc
      _ ≤ C^2 * (2*(x/M + y/M)) := by
        rw [mul_pow]
        apply mul_le_mul_of_nonneg_left _ (sq_nonneg C)
        nlinarith [sq_nonneg (Real.sqrt (x/M) - Real.sqrt (y/M))]
      _ = 2*C^2*(x+y)/M := by ring
      _ ≤ _ := (div_le_iff₀ hM).mpr (by rw [mul_comm (e^2)];exact (div_le_iff₀ (by positivity)).mp hs)
  refine (bound n M hn hm P hP a ma ha O ho hpo hnO d hd hd').trans (measure_mono ?_)
  intro xs hxs U hU
  exact (hxs U hU).trans (step _ _ (Nat.cast_nonneg _) hlog h)

end
