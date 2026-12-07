-- Prove2me | solution 1 for Kyprianou.Ch10.Grey.positive_cumulant_ratio_exponential
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-06T12:55:52.996001+00:00
-- url     : https://prove2.me/submissions/87f005e2-13dd-4e32-9304-3432a8cb163e

import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

set_option autoImplicit false
open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology
open Kyprianou.Ch10

theorem solution (T : Mechanism.Parameters) (u : ℝ → Time → ℝ)
    (hu : Mechanism.HasCumulantODE u T) (D : ℝ → ℝ)
    (hDc : ContinuousOn D (Ioi 0))
    (hD : ∀ r : ℝ, 0 < r →
      HasDerivAt (fun a : ℝ => Mechanism.psi T a.toNNReal) (D r) r)
    (hψp : ∀ r : ℝ, 0 < r → 0 < Mechanism.psi T r.toNNReal)
    (θ : Time) (hθ : 0 < θ) (t : ℝ) (ht : 0 ≤ t)
    (hup : ∀ s : ℝ, 0 ≤ s → 0 < u s θ) :
    Mechanism.psi T (u t θ).toNNReal / Mechanism.psi T θ =
      Real.exp (-(∫ s in (0 : ℝ)..t, D (u s θ))) := by
  let v := fun s : ℝ => u s θ
  let ψ := fun r : ℝ => Mechanism.psi T r.toNNReal
  let f := fun s : ℝ => Real.log (ψ (v s))
  have hv (s : ℝ) (hs : 0 ≤ s) : HasDerivWithinAt v (-ψ (v s)) (Ici 0) s :=
    (hu.2 s hs θ).2
  have hcV : ContinuousOn v (Ici 0) := fun s hs => (hv s hs).continuousWithinAt
  have hlog (s : ℝ) (hs : 0 ≤ s) : HasDerivWithinAt f (-D (v s)) (Ici 0) s := by
    have hP := hψp (v s) (hup s hs)
    have H := (((hD (v s) (hup s hs)).comp_hasDerivWithinAt s (hv s hs))).log hP.ne'
    have he : D (v s) * (-ψ (v s)) / ψ (v s) = -D (v s) := by
      rw [mul_neg,neg_div,mul_div_cancel_right₀ _ hP.ne']
    change HasDerivWithinAt f (D (v s) * (-ψ (v s)) / ψ (v s)) (Ici 0) s at H
    exact he ▸ H
  have hcont : ContinuousOn f (Icc 0 t) :=
    fun s hs => (hlog s hs.1).continuousWithinAt.mono (fun _ hr => hr.1)
  have hd (s : ℝ) (hs : s ∈ Ioo 0 t) : HasDerivAt f (-D (v s)) s :=
    (hlog s hs.1.le).hasDerivAt (Ici_mem_nhds hs.1)
  have hDc' : ContinuousOn (fun s => -D (v s)) (Icc 0 t) :=
    (hDc.comp (hcV.mono (fun _ hr => hr.1)) (fun s hs => hup s hs.1)).neg
  have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht hcont hd
    (hDc'.intervalIntegrable_of_Icc ht)
  rw [intervalIntegral.integral_neg] at hi
  have ht' : 0 < ψ (v t) := hψp _ (hup t ht)
  have h0' : 0 < ψ (v 0) := hψp _ (hup 0 le_rfl)
  change -(∫ s in (0 : ℝ)..t, D (v s)) = Real.log (ψ (v t)) - Real.log (ψ (v 0)) at hi
  rw [← Real.log_div ht'.ne' h0'.ne'] at hi
  have H := congrArg Real.exp hi
  rw [Real.exp_log (div_pos ht' h0')] at H
  have he : ψ (v 0) = Mechanism.psi T θ := by
    simp [ψ,v,hu.1 θ]
  simpa only [he,v,ψ] using H.symm
