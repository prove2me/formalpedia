-- Prove2me | solution 1 for LeastSquares.l1BallImage_coveringNumber_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T13:34:35.846312+00:00
-- url     : https://prove2.me/submissions/ea6a137f-4bd5-499e-a229-af3f04943297

import Definitions.hex_6a.hex_5a.Def_SLT_LeastSquares_L1Regression_L1LocalizedBall
import Definitions.hex_e6.hex_31.Def_SLT_LeastSquares_Localization
import Definitions.hex_9d.hex_b4.Def_SLT_MetricEntropy
import Definitions.hex_de.hex_10.Def_SLT_CoveringNumber
import Definitions.hex_11.hex_f1.Def_SLT_LeastSquares_L1Regression_L1CoveringBound
import Theorems.hex_ca.hex_0b.Thm_LeastSquares_maureyNet_card_le
import Theorems.hex_76.hex_d9.Thm_LeastSquares_exists_maureyAvg_close
import Theorems.hex_cd.hex_77.Thm_LeastSquares_EmpiricalSpace_ofFun_toFun
import Theorems.hex_33.hex_5c.Thm_LeastSquares_EmpiricalSpace_toFun_ofFun
import Theorems.hex_f3.hex_ad.Thm_LeastSquares_RegressionModel_response_apply
attribute [local simp] LeastSquares.EmpiricalSpace.ofFun_toFun
attribute [local simp] LeastSquares.EmpiricalSpace.toFun_ofFun
attribute [local simp] LeastSquares.RegressionModel.response_apply



set_option autoImplicit false
open MeasureTheory Finset BigOperators Real ProbabilityTheory Metric Set
open scoped NNReal ENNReal
open LeastSquares
variable {n d : ℕ}
namespace LeastSquares
theorem _root_.solution {R ε : ℝ} (hR : 0 ≤ R) (hε : 0 < ε)
    (x : Fin n → EuclideanSpace ℝ (Fin d)) (hcol : columnNormBound x) (hn : 0 < n) :
    coveringNumber ε (l1BallImage x R) ≤ (2 * d + 1) ^ ⌈R ^ 2 / ε ^ 2⌉₊ := by
  classical
  -- Handle R = 0 separately
  by_cases hR0 : R = 0
  · subst hR0
    -- l1BallImage x 0 = {0} since only θ = 0 satisfies ‖θ‖₁ ≤ 0
    have hsubset : l1BallImage x 0 ⊆ {0} := by
      intro v hv
      obtain ⟨θ, hθ_norm, hv_eq⟩ := hv
      have hθ0 : θ = 0 := by
        have hl1_nonneg : 0 ≤ l1norm θ := Finset.sum_nonneg (fun i _ => norm_nonneg _)
        have hl1_zero : l1norm θ = 0 := le_antisymm hθ_norm hl1_nonneg
        ext j
        have hcoord : ‖θ j‖ = 0 := by
          have hsum : ∑ i, ‖θ i‖ = 0 := hl1_zero
          exact Finset.sum_eq_zero_iff_of_nonneg (fun i _ => norm_nonneg _) |>.1 hsum j (by simp)
        exact norm_eq_zero.1 hcoord
      rw [Set.mem_singleton_iff, hv_eq, hθ0]
      funext i
      simp only [inner_zero_left, mul_zero]
      rfl
    have hnet : IsENet ({0} : Finset (EmpiricalSpace n)) ε (l1BallImage x 0) := by
      intro v hv
      have hv0 : v = 0 := hsubset hv
      rw [hv0]
      exact Set.mem_iUnion₂.mpr ⟨0, by simp, Metric.mem_closedBall_self (le_of_lt hε)⟩
    calc coveringNumber ε (l1BallImage x 0)
        ≤ ({0} : Finset (EmpiricalSpace n)).card := coveringNumber_le_card hnet
      _ = 1 := by simp [Finset.card_singleton]
      _ ≤ (2 * d + 1) ^ ⌈0 ^ 2 / ε ^ 2⌉₊ := by simp
  · have hRpos : 0 < R := lt_of_le_of_ne hR (fun h => hR0 h.symm)
    set k : ℕ := ⌈R ^ 2 / ε ^ 2⌉₊ with hk_def
    let N : Finset (EmpiricalSpace n) := maureyNet x R k
    have hcard : (N.card : WithTop ℕ) ≤ (2 * d + 1) ^ k := by
      exact_mod_cast maureyNet_card_le x R k
    -- Show N is an ε-net
    have hnet : IsENet N ε (l1BallImage x R) := by
      intro v hv
      obtain ⟨θ, hθ_norm, hv_eq⟩ := hv
      -- Get close average from Maurey's lemma
      have hk' : R ^ 2 ≤ (k : ℝ) * ε ^ 2 := by
        have := Nat.le_ceil (R ^ 2 / ε ^ 2)
        have hk'' : (R ^ 2 / ε ^ 2) ≤ k := by simpa [hk_def] using this
        have hε2 : 0 < ε ^ 2 := by nlinarith
        have := (div_le_iff₀ hε2).1 hk''
        simpa [mul_comm, mul_left_comm, mul_assoc] using this
      obtain ⟨f, hf⟩ := exists_maureyAvg_close x θ hRpos hε hθ_norm hcol hn k hk'
      have hmem : maureyAvg x R k f ∈ N := by
        have : maureyAvg x R k f ∈ Finset.univ.image (maureyAvg x R k) :=
          Finset.mem_image.mpr ⟨f, Finset.mem_univ f, rfl⟩
        simp only [N, maureyNet, this]
      have hdist : dist v (maureyAvg x R k f) ≤ ε := by
        rw [dist_comm, hv_eq]
        exact hf
      exact Set.mem_iUnion₂.mpr ⟨_, hmem, Metric.mem_closedBall.mpr hdist⟩
    exact (coveringNumber_le_card hnet).trans hcard
end LeastSquares
