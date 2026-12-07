-- Prove2me | solution 1 for Kyprianou.Ch10.Grey.actual_cumulant_positive_time_ode
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-07T00:44:50.149871+00:00
-- url     : https://prove2.me/submissions/c244d728-aff0-4b63-ab19-bed68408def7

import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01
import Theorems.hex_c3.hex_ca.Thm_Kyprianou_Ch10_Grey_actual_cumulant_positive_spatial_derivative_bound
import Theorems.hex_63.hex_0a.Thm_Kyprianou_Ch10_Grey_actual_cumulant_average_positive_derivative
import Theorems.hex_f5.hex_e9.Thm_Kyprianou_Ch10_Parallel_flow_average_derivative_within
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Instances.NNReal.Lemmas

open MeasureTheory Set
open scoped NNReal ENNReal
open Kyprianou.Ch10
set_option autoImplicit false

theorem solution
    {Ω : Type*} [MeasurableSpace Ω]
    (Y : CSBPRaw Ω) (u : Time → Time → Time) (hu : HasCumulant Y u)
    (hmass : ∀ t, 0 < Y.law 1 {w | Y.process t w ∈ Ioo 0 ⊤})
    (hTime : ∀ q > 0, Continuous (fun s : ℝ => (u s.toNNReal q : ℝ)))
    (hMono : ∀ t, Monotone (u t))
    (hS : ∀ s t θ, u (s + t) θ = u s (u t θ))
    (θ : Time) (hθ : 0 < θ) (t : ℝ) (ht : 0 ≤ t) :
    let V := fun q : ℝ => ∫ s in (0:ℝ)..1, (u s.toNNReal q.toNNReal : ℝ)
    let U := fun s : ℝ => (u s.toNNReal θ : ℝ)
    HasDerivWithinAt U (((u 1 (u t.toNNReal θ) : ℝ) - U t) / deriv V (U t)) (Ici 0) t := by
  dsimp only
  let V := fun q : ℝ => ∫ s in (0:ℝ)..1, (u s.toNNReal q.toNNReal : ℝ)
  let U := fun s : ℝ => (u s.toNNReal θ : ℝ)
  have hPos : 0 < U t := by
    by_contra! hn
    have hz : U t = 0 := le_antisymm hn (u t.toNNReal θ).coe_nonneg
    obtain ⟨c,hc,hDer,_⟩ := Kyprianou.Ch10.Grey.actual_cumulant_positive_spatial_derivative_bound
      Y u hu t.toNNReal (θ : ℝ) (by exact_mod_cast hθ) (hmass _)
    have hmin : IsLocalMin (fun q : ℝ => (u t.toNNReal q.toNNReal : ℝ)) (θ : ℝ) := by
      apply (show IsMinOn (fun q : ℝ => (u t.toNNReal q.toNNReal : ℝ)) univ (θ : ℝ) from ?_).isLocalMin Filter.univ_mem
      intro q _
      change (u t.toNNReal ((θ : ℝ).toNNReal) : ℝ) ≤ _
      rw [Real.toNNReal_coe]
      change U t ≤ _
      rw [hz]
      exact (u t.toNNReal q.toNNReal).coe_nonneg
    exact hc.ne' (hmin.hasDerivAt_eq_zero hDer)
  obtain ⟨d, hd, hD⟩ := Kyprianou.Ch10.Grey.actual_cumulant_average_positive_derivative Y u hu hmass hTime
    hMono (U t) hPos
  have hAvg (s : ℝ) (hs : 0 ≤ s) : V (U s) = ∫ r in s..s + 1, U r := by
    have he (r : ℝ) (hr : r ∈ uIcc (0:ℝ) 1) :
        (u r.toNNReal (U s).toNNReal : ℝ) = U (r + s) := by
      rw [uIcc_of_le zero_le_one] at hr
      change (u r.toNNReal ((u s.toNNReal θ : ℝ).toNNReal) : ℝ) = _
      rw [Real.toNNReal_coe, ← hS, ← Real.toNNReal_add hr.1 hs]
    change (∫ r in (0:ℝ)..1, (u r.toNNReal (U s).toNNReal : ℝ)) = _
    rw [intervalIntegral.integral_congr he]
    simpa only [zero_add, add_comm 1 s] using
      (intervalIntegral.integral_comp_add_right U (a := (0:ℝ)) (b := 1) s)
  have hO := Kyprianou.Ch10.Parallel.flow_average_derivative_within
    (u := U) (V := V) ht (hTime θ hθ) hD hd.ne' hAvg
  have he : U (t + 1) = (u 1 (u t.toNNReal θ) : ℝ) := by
    change (u (t + 1).toNNReal θ : ℝ) = _
    rw [add_comm, Real.toNNReal_add zero_le_one ht, Real.toNNReal_one, hS]
  rw [he, ← hD.deriv] at hO
  exact hO
