-- Prove2me | solution 1 for Mata2024.Bridges.cosineAveragingSinc
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-10T17:58:51.569137+00:00
-- url     : https://prove2.me/submissions/f9cc3f99-b9f9-4c6d-b82d-08ad1bdd8301

import Mathlib
open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology
set_option autoImplicit false

theorem solution (z : ℝ) :
    (∫⁻ t in Ioc (0:ℝ) 1, ENNReal.ofReal (1-Real.cos (t*z)) ∂volume) =
      ENNReal.ofReal (1-Real.sinc z) := by
  let f (t : ℝ) := 1-Real.cos (t*z)
  let μ := volume.restrict (Ioc (0:ℝ) 1)
  have hc : Continuous f := by unfold f; fun_prop
  have hi : IntervalIntegrable f volume 0 1 := hc.intervalIntegrable _ _
  have hn : ∀ᵐ t ∂μ, 0≤f t := ae_of_all _ (fun t => sub_nonneg.mpr (Real.cos_le_one _))
  have hi' : Integrable f μ := (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp hi
  rw [← ofReal_integral_eq_lintegral_ofReal hi' hn,← intervalIntegral.integral_of_le zero_le_one]
  congr 1
  by_cases hz : z=0
  · simp [f,hz]
  · let G (t : ℝ) := t-Real.sin (t*z)/z
    have H (t : ℝ) : HasDerivAt G (f t) t := by
      have hs := ((hasDerivAt_id t).mul_const z).sin.div_const z
      have hs' : HasDerivAt (fun u : ℝ => Real.sin (u*z)/z) (Real.cos (t*z)) t := by
        simpa only [id_eq,one_mul,mul_div_cancel_right₀ _ hz] using hs
      exact (hasDerivAt_id t).sub hs'
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => H t) hi]
    simp [G,Real.sinc_of_ne_zero hz]
