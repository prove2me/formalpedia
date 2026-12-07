-- Prove2me | solution 1 for QMaxCutBeyond.TwoQubit.eq_24
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-06T22:10:39.376226+00:00
-- url     : https://prove2.me/submissions/0b5ac94a-21e6-4d86-9591-7e5b82f43296

import Mathlib
import Definitions.hex_1a.hex_95.Def_QMaxCutBeyond_TwoQubit_Setting
import Theorems.hex_d4.hex_6d.Thm_QMaxCutBeyond_TwoQubit_weighted_eq_15
import Theorems.hex_63.hex_0c.Thm_QMaxCutBeyond_TwoQubit_weighted_eq_18_19

open QMaxCutBeyond.TwoQubit

theorem solution {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (w : Sym2 (Fin n) → ℝ) (hw : ∀ e, 0 ≤ w e) :
    ∃ z : Config n, ∀ ψ : Config n → ℂ, IsUnitState ψ →
      (4 * totalWeight G w + ∑ v, maxIncident G w v) * energy (hamiltonian G w) ψ ≤
        3 * (2 * totalWeight G w + ∑ v, maxIncident G w v) *
          energy (hamiltonian G w) (basisState z) := by
  obtain ⟨z, -, h18, h19⟩ := weighted_eq_18_19 G w hw
  refine ⟨z, fun ψ hψ => ?_⟩
  have hW : 0 ≤ totalWeight G w := Finset.sum_nonneg fun e _ => hw e
  have hS : 0 ≤ ∑ v, maxIncident G w v :=
    Finset.sum_nonneg fun v _ => NNReal.coe_nonneg _
  have h1 := h18 ψ hψ
  have h2 := weighted_eq_15 G w hw ψ hψ
  rw [h19]
  nlinarith [mul_le_mul_of_nonneg_left h1 (by linarith : (0:ℝ) ≤ 2 * totalWeight G w + ∑ v, maxIncident G w v),
    mul_le_mul_of_nonneg_left h2 (by linarith : (0:ℝ) ≤ 2 * totalWeight G w)]
