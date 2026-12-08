-- Prove2me | solution 1 for Noba2018.Periodic.oneSignMixtureBound
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-08T21:07:49.562744+00:00
-- url     : https://prove2.me/submissions/a3d28d87-313d-448b-a995-1878f40782a6

import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic

open MeasureTheory Set
noncomputable section
set_option autoImplicit false


theorem solution (μ : Measure ℝ) (G : ℝ → ℝ) (b x a : ℝ) (hbx : b ≤ x)
    (hleft : ∀ t, 0 < t → t < a → G t ≤ 0)
    (hright : ∀ t, 0 < t → a < t → 0 ≤ G t)
    (hIb : IntegrableOn (fun t => Real.exp (-t*b)*G t) (Ioi 0) μ)
    (hIx : IntegrableOn (fun t => Real.exp (-t*x)*G t) (Ioi 0) μ) :
    (∫ t in Ioi (0 : ℝ), Real.exp (-t*x)*G t ∂μ) ≤
      Real.exp (-a*(x-b))*(∫ t in Ioi (0 : ℝ), Real.exp (-t*b)*G t ∂μ) := by
  rw [← integral_const_mul]
  refine setIntegral_mono_on hIx (hIb.const_mul _) measurableSet_Ioi ?_
  intro t ht
  have ht0 : 0 < t := ht
  have hsplit : Real.exp (-t * x) = Real.exp (-t * b) * Real.exp (-t * (x - b)) := by
    rw [← Real.exp_add]; ring_nf
  have hpos : 0 < Real.exp (-t * b) := Real.exp_pos _
  rw [hsplit]
  have key : Real.exp (-t * (x - b)) * G t ≤ Real.exp (-a * (x - b)) * G t := by
    rcases lt_trichotomy t a with h | h | h
    · have hG := hleft t ht0 h
      have : Real.exp (-a * (x - b)) ≤ Real.exp (-t * (x - b)) := by
        apply Real.exp_le_exp.mpr; nlinarith
      exact mul_le_mul_of_nonpos_right this hG
    · rw [h]
    · have hG := hright t ht0 h
      have : Real.exp (-t * (x - b)) ≤ Real.exp (-a * (x - b)) := by
        apply Real.exp_le_exp.mpr; nlinarith
      exact mul_le_mul_of_nonneg_right this hG
  calc Real.exp (-t * b) * Real.exp (-t * (x - b)) * G t
      = Real.exp (-t * b) * (Real.exp (-t * (x - b)) * G t) := by ring
    _ ≤ Real.exp (-t * b) * (Real.exp (-a * (x - b)) * G t) := mul_le_mul_of_nonneg_left key hpos.le
    _ = Real.exp (-a * (x - b)) * (Real.exp (-t * b) * G t) := by ring
