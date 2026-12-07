-- Prove2me | solution 1 for Kyprianou.Ch10.Grey.actual_cumulant_average_positive_derivative
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-06T23:20:09.212629+00:00
-- url     : https://prove2.me/submissions/b101b1fc-bb4c-4dcc-917f-f21eafe05e65

import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01
import Theorems.hex_c3.hex_ca.Thm_Kyprianou_Ch10_Grey_actual_cumulant_positive_spatial_derivative_bound
import Theorems.hex_b0.hex_b6.Thm_Kyprianou_Ch10_Grey_positive_average_spatial_derivative
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.SpecialFunctions.Exp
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
    (hMono : ∀ t, Monotone (u t)) (a : ℝ) (ha : 0 < a) :
    ∃ d > 0, HasDerivAt
      (fun q : ℝ => ∫ s in (0:ℝ)..1, (u s.toNNReal q.toNNReal : ℝ)) d a := by
  let F (q s : ℝ) : ℝ := u s.toNNReal q.toNNReal
  let D (q s : ℝ) : ℝ := deriv (fun x => F x s) q
  have hD (q : ℝ) (hq : 0 < q) (s : ℝ) :
      0 < D q s ∧ HasDerivAt (fun z => F z s) (D q s) q ∧
      D q s ≤ (Real.exp (-1) / q) * Real.exp (F q s) := by
    obtain ⟨d, hd, hDer, hb⟩ :=
      Kyprianou.Ch10.Grey.actual_cumulant_positive_spatial_derivative_bound Y u hu s.toNNReal q hq (hmass _)
    have he : D q s = d := hDer.deriv
    rw [he]
    exact ⟨hd, hDer, hb⟩
  refine Kyprianou.Ch10.Grey.positive_average_spatial_derivative F D
    (fun q hq => hTime _ (Real.toNNReal_pos.mpr hq))
    (fun q hq s => (hD q hq s).2.1)
    (fun q hq s _ => (hD q hq s).1) ?_ a ha
  intro x hx
  let b := 3*x/2
  have hb : 0 < b := by dsimp [b]; positivity
  obtain ⟨r, _, hr⟩ := isCompact_Icc.exists_isMaxOn
    (show (Icc (0:ℝ) 1).Nonempty from ⟨0, le_rfl, zero_le_one⟩)
    (hTime b.toNNReal (Real.toNNReal_pos.mpr hb)).continuousOn
  refine ⟨(Real.exp (-1) / (x/2)) * Real.exp (F b r), ?_⟩
  intro q hq s hs
  have hx2 : 0 < x/2 := by positivity
  have hqp : 0 < q := hx2.trans hq.1
  rw [Real.norm_of_nonneg (hD q hqp s).1.le]
  refine (hD q hqp s).2.2.trans (mul_le_mul ?_ ?_ (Real.exp_pos _).le (by positivity))
  · exact div_le_div_of_nonneg_left (Real.exp_pos _).le hx2 hq.1.le
  · apply Real.exp_monotone
    refine le_trans ?_ (hr hs)
    exact_mod_cast hMono s.toNNReal (Real.toNNReal_mono hq.2.le)
