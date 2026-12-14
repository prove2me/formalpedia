-- Prove2me | solution 1 for NAGFlow.Nesterov.v_formulas
-- status  : ACCEPTED   (prove)
-- author  : @jianyq
-- created : 2026-12-14T11:58:48.782607+00:00
-- url     : https://prove2.me/submissions/c8e92264-02f2-4803-a1af-8278c4871926

import Mathlib
import Definitions.hex_81.hex_4e.Def_NAGFlow_Nesterov_Setting

open NAGFlow.Nesterov

theorem solution {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (gradf : V → V) (μ αk γk γk1 : ℝ) (hα : 0 < αk) (hγ : 0 < γk) (hγ1 : 0 < γk1)
    (xk yk vk vk1 : V) (hstep : IsScheme96Step gradf μ αk γk γk1 xk yk vk vk1) :
    vk = yk + (γk1 / (αk * γk)) • (yk - xk) ∧
      vk1 = yk + ((1 - αk) / αk) • (yk - xk) - (αk / γk1) • gradf yk := by
  have hd : vk - yk = (γk1 / (αk * γk)) • (yk - xk) := by
    calc
      vk - yk = (γk1 / γk) • ((γk / γk1) • (vk - yk)) := by
        rw [← mul_smul, show γk1 / γk * (γk / γk1) = 1 by field_simp, one_smul]
      _ = (γk1 / (αk * γk)) • (yk - xk) := by
        rw [← hstep.y_eq, ← mul_smul, show γk1 / γk * (1 / αk) = γk1 / (αk * γk) by
          field_simp]
  refine ⟨by rw [← hd]; abel, ?_⟩
  have hc : (1 - αk * (μ / γk1)) * (γk1 / (αk * γk)) = (1 - αk) / αk := by
    field_simp
    linarith [(div_eq_iff hα.ne').mp hstep.gamma_eq]
  calc
    vk1 = vk + αk • ((μ / γk1) • (yk - vk) - (1 / γk1) • gradf yk) := by
      rw [← hstep.v_eq, ← mul_smul, mul_one_div, div_self hα.ne', one_smul]
      abel
    _ = yk + (1 - αk * (μ / γk1)) • (vk - yk) - (αk / γk1) • gradf yk := by
      rw [show αk / γk1 = αk * (1 / γk1) by ring]
      module
    _ = _ := by rw [hd, ← mul_smul, hc]
