-- Prove2me | solution 1 for Noba2018.Periodic.Bridges.causalConvolutionGaussianJet
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-08T20:16:14.61381+00:00
-- url     : https://prove2.me/submissions/7e88832f-4c77-4378-886d-8b7ed3afa43d

import Theorems.hex_dc.hex_2a.Thm_Noba2018_Periodic_Bridges_causalConvolutionIntegrationByParts
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic.Ring
open MeasureTheory Set
noncomputable section
set_option autoImplicit false

theorem solution (C V V' ρ ρ' : ℝ → ℝ) (s k : ℝ) (hs : 0 < s)
    (hDiff : HasDerivAt (deriv C)
      (V s * ρ 0 + ∫ z in (0:ℝ)..s, V z * ρ' (s-z)) s)
    (hData : k ≠ 0 → V 0 = 0 ∧ ContinuousOn V (Icc 0 s) ∧
      (∀ t ∈ Ioo (0:ℝ) s, HasDerivAt V (V' t) t) ∧
      IntervalIntegrable V' volume 0 s ∧ ContinuousOn ρ (Icc 0 s) ∧
      (∀ t ∈ Ioo (0:ℝ) s, HasDerivAt ρ (ρ' t) t) ∧ ContinuousOn ρ' (Icc 0 s)) :
    k * iteratedDeriv 2 C s = ∫ u in Ioo (0:ℝ) s, ρ u * (k * V' (s-u)) := by
  by_cases hk : k = 0
  · simp [hk]
  obtain ⟨h0,hCV,hV',hVI,hCρ,hDρ,hCρ'⟩ := hData hk
  have H := Noba2018.Periodic.Bridges.causalConvolutionIntegrationByParts
    V V' ρ ρ' 0 s hs hCV hV' hVI (by simpa only [zero_add] using hCρ)
    (by simpa only [zero_add] using hDρ) (by simpa only [zero_add] using hCρ')
  simp only [zero_add,h0,zero_mul] at H
  rw [show iteratedDeriv 2 C = deriv (deriv C) by
    simpa only [iteratedDeriv_one] using (iteratedDeriv_succ (n := 1) (f := C)),hDiff.deriv,H]
  rw [← intervalIntegral.integral_const_mul]
  have F := intervalIntegral.integral_comp_sub_left (a := 0) (b := s)
    (fun z : ℝ => k * (V' z * ρ (s-z))) s
  rw [sub_self,sub_zero] at F
  have he (z : ℝ) : k * (V' (s-z) * ρ (s-(s-z))) = ρ z * (k * V' (s-z)) := by
    rw [show s-(s-z)=z by ring]
    ring
  simp_rw [he] at F
  rw [← F,intervalIntegral.integral_of_le hs.le,integral_Ioc_eq_integral_Ioo]
