-- Prove2me | solution 1 for NAGFlow.Nesterov.direct_computation
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-04T21:18:54.712115+00:00
-- url     : https://prove2.me/submissions/04b96b5c-1436-4979-924b-b0732cbef812

import Mathlib
import Definitions.hex_81.hex_4e.Def_NAGFlow_Nesterov_Setting

open NAGFlow.Nesterov

theorem solution {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (gradf : V → V) (μ αk γk γk1 : ℝ) (hα : 0 < αk) (hγ : 0 < γk) (hγ1 : 0 < γk1)
    (xk yk vk vk1 : V) (hstep : IsScheme96Step gradf μ αk γk γk1 xk yk vk vk1) (xstar : V) :
    γk1 / 2 * ‖vk1 - xstar‖ ^ 2 - γk / 2 * (1 - αk) * ‖vk - xstar‖ ^ 2 =
      αk * (inner ℝ (gradf yk) (xstar - yk) + μ / 2 * ‖xstar - yk‖ ^ 2)
        + (1 - αk) * (inner ℝ (gradf yk) (xk - yk) + μ / 2 * ‖xk - yk‖ ^ 2)
        + αk ^ 2 / (2 * γk1) * ‖gradf yk‖ ^ 2
        - μ * (1 - αk) / (2 * αk * γk) * (γk + μ * αk) * ‖yk - xk‖ ^ 2 := by
  obtain ⟨hge, hye, hve⟩ := hstep
  have hαne : αk ≠ 0 := hα.ne'
  have hγne : γk ≠ 0 := hγ.ne'
  have hγ1ne : γk1 ≠ 0 := hγ1.ne'
  have hg : γk1 = γk + αk * (μ - γk) := by
    field_simp at hge; linarith
  set c1 : ℝ := γk1 / (αk * γk) with hc1
  set s : ℝ := αk * μ / γk1 with hs
  set t : ℝ := αk / γk1 with ht
  have hv : vk = yk + c1 • (yk - xk) := by
    have := congrArg (fun z => (γk1 / γk) • z) hye
    simp only [smul_smul] at this
    rw [show γk1 / γk * (1 / αk) = c1 by rw [hc1]; field_simp,
      show γk1 / γk * (γk / γk1) = 1 by field_simp, one_smul] at this
    rw [this]; abel
  have hv1 : vk1 = vk + s • (yk - vk) - t • gradf yk := by
    have := congrArg (fun z => αk • z) hve
    simp only [smul_smul, smul_sub] at this
    rw [show αk * (1 / αk) = 1 by field_simp, one_smul,
      show αk * (μ / γk1) = s by rw [hs]; ring,
      show αk * (1 / γk1) = t by rw [ht]; ring] at this
    rw [one_smul] at this
    rw [← sub_eq_zero]; rw [← sub_eq_zero] at this; rw [← this]; module
  set w := yk - xstar with hw
  set d := yk - xk with hd
  set g := gradf yk with hgd
  have e1 : vk - xstar = w + c1 • d := by rw [hv, hw, hd]; abel
  have e2 : vk1 - xstar = w + ((1 - s) * c1) • d - t • g := by
    rw [hv1, hv, hw, hd]; module
  have e3 : xstar - yk = -w := by rw [hw]; abel
  have e4 : xk - yk = -d := by rw [hd]; abel
  rw [e1, e2, e3, e4]
  simp only [← real_inner_self_eq_norm_sq, inner_add_left, inner_add_right, inner_sub_left,
    inner_sub_right, real_inner_smul_left, real_inner_smul_right, inner_neg_left,
    inner_neg_right, real_inner_comm w d, real_inner_comm w g, real_inner_comm d g]
  rw [hc1, hs, ht]
  subst hg; field_simp; ring
