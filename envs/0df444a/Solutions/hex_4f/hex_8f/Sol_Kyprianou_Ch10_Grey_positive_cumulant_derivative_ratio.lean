-- Prove2me | solution 1 for Kyprianou.Ch10.Grey.positive_cumulant_derivative_ratio
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-06T12:54:52.858747+00:00
-- url     : https://prove2.me/submissions/9e951290-2fed-4d5f-baed-56722109111a

import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

set_option autoImplicit false
open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology
open Kyprianou.Ch10

theorem solution (T : Mechanism.Parameters) (u : ℝ → Time → ℝ)
    (hu : Mechanism.HasCumulantODE u T)
    (hψc : ContinuousOn (fun r : ℝ => Mechanism.psi T r.toNNReal) (Ioi 0))
    (hψp : ∀ r : ℝ, 0 < r → 0 < Mechanism.psi T r.toNNReal)
    (hup : ∀ t : ℝ, 0 ≤ t → ∀ θ : Time, 0 < θ → 0 < u t θ)
    (t : ℝ) (ht : 0 ≤ t) (q k : ℝ) (hq : 0 < q)
    (hd : HasDerivAt (fun r : ℝ => u t r.toNNReal) k q) :
    k = Mechanism.psi T (u t q.toNNReal).toNNReal / Mechanism.psi T q.toNNReal := by
  let ψ := fun r : ℝ => Mechanism.psi T r.toNNReal
  let g := fun r : ℝ => (ψ r)⁻¹
  let G := fun r : ℝ => ∫ z in (1 : ℝ)..r, g z
  have hGc : ContinuousOn g (Ioi 0) :=
    hψc.inv₀ fun r hr => (hψp r hr).ne'
  have hD (r : ℝ) (hr : 0 < r) : HasDerivAt G (g r) r := by
    have hp : uIcc (1 : ℝ) r ⊆ Ioi 0 := by
      intro a ha
      exact (lt_min zero_lt_one hr).trans_le ha.1
    have hc : ContinuousAt g r := (hGc r hr).continuousAt (Ioi_mem_nhds hr)
    exact intervalIntegral.integral_hasDerivAt_right (hGc.mono hp).intervalIntegrable
      (hGc.stronglyMeasurableAtFilter isOpen_Ioi r hr) hc
  have hFlow (r : ℝ) (hr : 0 < r) : G (u t r.toNNReal) = G r - t := by
    let f := fun s : ℝ => G (u s r.toNNReal) + s
    have hF (s : ℝ) (hs : 0 ≤ s) : HasDerivWithinAt f 0 (Ici 0) s := by
      have h1 := (hu.2 s hs r.toNNReal).2
      have hp := hup s hs r.toNNReal (Real.toNNReal_pos.mpr hr)
      have h2 := (hD (u s r.toNNReal) hp).comp_hasDerivWithinAt s h1
      have H := h2.add (hasDerivWithinAt_id (s := Ici 0) s)
      have hNZ : ψ (u s r.toNNReal) ≠ 0 := (hψp _ hp).ne'
      have hE : g (u s r.toNNReal) * (-ψ (u s r.toNNReal)) + 1 = 0 := by
        simp [g,mul_neg,inv_mul_cancel₀ hNZ]
      change HasDerivWithinAt f (g (u s r.toNNReal) * (-ψ (u s r.toNNReal)) + 1) (Ici 0) s at H
      exact hE ▸ H
    have hFc : ContinuousOn f (Ici 0) := fun s hs => (hF s hs).continuousWithinAt
    have hFd (s : ℝ) (hs : s ∈ interior (Ici 0)) : HasDerivAt f 0 s := by
      rw [interior_Ici] at hs
      exact (hF s hs.le).hasDerivAt (Ici_mem_nhds hs)
    have hDif : DifferentiableOn ℝ f (interior (Ici 0)) :=
      fun s hs => (hFd s hs).differentiableAt.differentiableWithinAt
    have hMono : MonotoneOn f (Ici 0) :=
      monotoneOn_of_deriv_nonneg (convex_Ici _) hFc hDif fun s hs => by rw [(hFd s hs).deriv]
    have hAnti : AntitoneOn f (Ici 0) :=
      antitoneOn_of_deriv_nonpos (convex_Ici _) hFc hDif fun s hs => by rw [(hFd s hs).deriv]
    have h0 : f 0 = G r := by simp [f,hu.1,Real.coe_toNNReal _ hr.le]
    have hEq : f t = f 0 := le_antisymm (hAnti (by simp) ht ht) (hMono (by simp) ht ht)
    have H : G (u t r.toNNReal) + t = G r := hEq.trans h0
    linarith
  have hp := hup t ht q.toNNReal (Real.toNNReal_pos.mpr hq)
  have H₁ := (hD (u t q.toNNReal) hp).comp q hd
  have H₂ := (hD q hq).sub_const t
  have he : (fun r : ℝ => G (u t r.toNNReal)) =ᶠ[nhds q] (fun r => G r-t) := by
    filter_upwards [Ioi_mem_nhds hq] with r hr
    exact hFlow r hr
  have hr := (H₁.congr_of_eventuallyEq he.symm).unique H₂
  have h1 : ψ (u t q.toNNReal) ≠ 0 := (hψp _ hp).ne'
  have h2 : ψ q ≠ 0 := (hψp _ hq).ne'
  change (ψ (u t q.toNNReal))⁻¹ * k = (ψ q)⁻¹ at hr
  change k = ψ (u t q.toNNReal) / ψ q
  field_simp at hr ⊢
  linarith
