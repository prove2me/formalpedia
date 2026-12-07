-- Prove2me | solution 1 for Kyprianou.Ch10.Grey.nonnegative_mechanism_prevents_upcross
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-06T10:53:35.569123+00:00
-- url     : https://prove2.me/submissions/6e46a0d5-9119-4925-b2fb-a6758302bf42

import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01
import Theorems.hex_cd.hex_db.Thm_Kyprianou_Ch10_Grey_nonnegative_derivative_prevents_downcross

set_option autoImplicit false
open Set Filter
open scoped NNReal ENNReal Topology
open Kyprianou.Ch10

theorem solution (T : Mechanism.Parameters) (u : ℝ → Time → ℝ)
    (hu : Mechanism.HasCumulantODE u T) (θ : Time) {s t a b : ℝ}
    (hs : 0 ≤ s) (hst : s ≤ t) (hab : a < b)
    (hpos : ∀ v ∈ Icc a b, 0 ≤ Mechanism.psi T (Real.toNNReal v))
    (hstart : u s θ ≤ a) : u t θ < b := by
  let f : ℝ → ℝ := fun r => -u (s+r) θ
  let d : ℝ → ℝ := fun r => Mechanism.psi T (Real.toNNReal (u (s+r) θ))
  have hC : ContinuousOn (fun r => -(u r θ)) (Ici (0 : ℝ)) := by
    intro r hr
    exact (hu.2 r hr θ).2.continuousWithinAt.neg
  have hf : ContinuousOn f (Icc 0 (t-s)) :=
    hC.comp (continuous_const.add continuous_id).continuousOn (fun r hr => add_nonneg hs hr.1)
  have hd (r : ℝ) (hr : r ∈ Ioo (0 : ℝ) (t-s)) : HasDerivAt f (d r) r := by
    have hr' : 0 < s+r := add_pos_of_nonneg_of_pos hs hr.1

    have hU : HasDerivAt (fun q : ℝ => u (s+q) θ) (-d r) r := by
      have h := (hu.2 (s+r) hr'.le θ).2.hasDerivAt (Ici_mem_nhds hr')
      exact (h.comp r ((hasDerivAt_id r).const_add s)).congr_deriv (by simp [d])
    have hh := hU.neg
    rw [neg_neg] at hh
    change HasDerivAt (-(fun q : ℝ => u (s+q) θ)) (d r) r
    exact hh
  have hD (r : ℝ) (_ : r ∈ Ioo (0 : ℝ) (t-s)) (hr : f r ∈ Icc (-b) (-a)) : 0 ≤ d r :=
    hpos _ ⟨neg_le_neg_iff.mp hr.2, neg_le_neg_iff.mp hr.1⟩
  have h := Kyprianou.Ch10.Grey.nonnegative_derivative_prevents_downcross f d
    (sub_nonneg.mpr hst) hf hd hD (neg_lt_neg hab) (by simpa [f] using neg_le_neg hstart)
  simpa [f, add_sub_cancel_left] using h
