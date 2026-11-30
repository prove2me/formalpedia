-- Prove2me | solution 1 for GRH.nonprincipal_abel_mangoldt_slope_linear_error
-- status  : ACCEPTED   (prove)
-- author  : @scuba8684
-- created : 2026-11-28T02:49:48.176105+00:00
-- url     : https://prove2.me/submissions/aa9c9e71-69fd-4d3f-a9d3-a3e39ce8af44

import Mathlib
open Finset Filter ArithmeticFunction DirichletCharacter
open scoped Topology

private lemma real_twist_sum (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q)
    (u : ℝ) (hu : 0 < u) :
    HasSum (fun n : ℕ => vonMangoldt n * (χ (n : ZMod q)).re * (n : ℝ)^(-u) / n)
      (-(deriv χ.LFunction (1+(u:ℂ)) / χ.LFunction (1+(u:ℂ))).re) := by
  let z : ℂ := 1 + (u:ℂ)
  have hz : 1 < z.re := by simpa [z] using hu
  have h := (LSeriesSummable_twist_vonMangoldt χ hz).hasSum
  change HasSum _ (LSeries _ z) at h
  rw [LSeries_twist_vonMangoldt_eq χ hz, ← deriv_LFunction_eq_deriv_LSeries χ hz,
      ← LFunction_eq_LSeries χ hz, neg_div] at h
  have hr := Complex.reCLM.hasSum h
  convert hr using 1
  · funext n
    by_cases hn : n = 0
    · subst n; simp [LSeries.term]
    · rw [LSeries.term_of_ne_zero hn]
      change _ = ((χ (n : ZMod q) * (vonMangoldt n : ℂ)) / (n:ℂ)^z).re
      have hn0 : 0 < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
      have hz' : z = ((1+u:ℝ):ℂ) := by simp [z]
      rw [hz', ← Complex.ofReal_natCast, ← Complex.ofReal_cpow hn0.le, Complex.div_ofReal_re,
        Complex.mul_re, Complex.ofReal_im, Complex.ofReal_re, mul_zero, sub_zero, Real.rpow_add hn0, Real.rpow_one, Real.rpow_neg hn0.le]
      ring
  · simp [z]

theorem solution (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1) :
    ∃ C ε : ℝ, 0 ≤ C ∧ 0 < ε ∧ ∀ u : ℝ, 0 < u → u < ε →
      let f := fun n : ℕ => vonMangoldt n * (χ (n : ZMod q)).re * (n : ℝ)^(-u) / n
      Summable f ∧ |(∑' n : ℕ, f n) + (deriv χ.LFunction 1 / χ.LFunction 1).re| ≤ C*u := by
  let g : ℂ → ℂ := fun z => deriv χ.LFunction z / χ.LFunction z
  have h := differentiable_LFunction hχ
  have hg : DifferentiableAt ℂ g 1 :=
    (h.deriv.differentiableAt).div h.differentiableAt (LFunction_apply_one_ne_zero hχ)
  obtain ⟨C,hC,hO⟩ := hg.hasDerivAt.isBigO_sub.exists_pos
  obtain ⟨ε,hε,hbound⟩ := Metric.eventually_nhds_iff.mp hO.bound
  refine ⟨C,ε,hC.le,hε,?_⟩
  intro u hu huε
  let z : ℂ := 1 + (u:ℂ)
  have hn : ‖z-1‖ = u := by simp [z,Real.norm_eq_abs,abs_of_pos hu]
  have hb := hbound (y := z) (by rwa [dist_eq_norm,hn])
  change ‖g z-g 1‖ ≤ C*‖z-1‖ at hb
  rw [hn] at hb
  have hs := real_twist_sum q χ u hu
  refine ⟨hs.summable, ?_⟩
  rw [hs.tsum_eq]
  change |-(g z).re + (g 1).re| ≤ C*u
  rw [show -(g z).re + (g 1).re = -((g z-g 1).re) by simp; ring, abs_neg]
  exact (Complex.abs_re_le_norm _).trans hb
