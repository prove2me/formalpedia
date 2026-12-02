-- Prove2me | solution 1 for StrongWeakEq.Discrete.continuity_of_h
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-01T14:59:42.293198+00:00
-- url     : https://prove2.me/submissions/40aeb1b3-6585-4e0e-ad9d-f4a3b7c21016

import Mathlib
import Definitions.hex_67.hex_91.Def_StrongWeakEq_Discrete_DiscreteModel

open StrongWeakEq.Discrete in
theorem solution {N : ℕ} {A : Fin N → Set (Fin N → ℝ)} {κ : ℕ → Fin N → (Fin N → ℝ) → ℝ}
    (hS : DStanding A κ) (j : Fin N) :
    ContinuousOn (fun u => dH κ u j) (DControls A) := by
  obtain ⟨b, hb, hbd⟩ := hS.summ
  have hpow : ∀ u ∈ DControls A, ∀ t : ℕ, u ^ t ∈ Matrix.rowStochastic ℝ (Fin N) := by
    intro u hu t
    have hstoch : u ∈ Matrix.rowStochastic ℝ (Fin N) :=
      Matrix.mem_rowStochastic_iff_sum.mpr
        ⟨fun j k => (hS.rows j (hu j)).1 k, fun j => (hS.rows j (hu j)).2⟩
    exact Submonoid.pow_mem _ hstoch t
  unfold dH
  refine continuousOn_tsum (u := fun t : ℕ => (N : ℝ) * b (t + 1)) ?_
    (((summable_nat_add_iff 1).mpr hb).mul_left (N : ℝ)) ?_
  · intro t
    apply continuousOn_finsetSum
    intro k _
    apply ContinuousOn.mul
    · exact (((continuous_id.pow t).matrix_elem j k)).continuousOn
    · refine (hS.cont (t + 1) k).comp (continuous_apply k).continuousOn ?_
      intro u hu
      exact hS.rows k (hu k)
  · intro t u hu
    rw [Real.norm_eq_abs]
    calc |∑ k, (u ^ t) j k * κ (t + 1) k (u k)|
        ≤ ∑ k, |(u ^ t) j k * κ (t + 1) k (u k)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _k : Fin N, b (t + 1) := by
          apply Finset.sum_le_sum
          intro k _
          rw [abs_mul]
          have h0 : 0 ≤ (u ^ t) j k := Matrix.nonneg_of_mem_rowStochastic (hpow u hu t)
          have h1 : (u ^ t) j k ≤ 1 := Matrix.le_one_of_mem_rowStochastic (hpow u hu t)
          have h2 := hbd (t + 1) k (u k) (hS.rows k (hu k))
          rw [abs_of_nonneg h0]
          nlinarith [abs_nonneg (κ (t + 1) k (u k))]
      _ = (N : ℝ) * b (t + 1) := by simp
