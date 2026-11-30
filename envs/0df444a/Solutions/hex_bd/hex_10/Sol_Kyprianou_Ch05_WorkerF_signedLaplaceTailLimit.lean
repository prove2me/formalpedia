-- Prove2me | solution 1 for Kyprianou.Ch05.WorkerF.signedLaplaceTailLimit
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T08:58:23.849993+00:00
-- url     : https://prove2.me/submissions/1846e0c0-a918-41b4-b81d-6ad2689abdae

import Theorems.hex_2f.hex_a1.Thm_Kyprianou_Ch05_WorkerF_compactifiedLaplaceTailLimit
import Mathlib.MeasureTheory.Measure.FiniteMeasure
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.Ring
open MeasureTheory Filter Set
open scoped NNReal ENNReal Topology
set_option autoImplicit false

/-- Add the fixed nonnegative correction measure to the approximants, apply compactified Laplace convergence and subtract its tail. The resulting corrected limit is nonnegative. -/
theorem solution
    (N : ℝ → FiniteMeasure ℝ) (B D : FiniteMeasure ℝ) (C : ℝ≥0)
    (hmass : ∀ᶠ x in atTop, (N x).mass ≤ C)
    (hs : ∀ᶠ x in atTop, (N x : Measure ℝ) (Iio 0) = 0)
    (hB : (B : Measure ℝ) (Iio 0) = 0) (hD : (D : Measure ℝ) (Iio 0) = 0)
    (hL : ∀ n : ℕ, Tendsto
      (fun x => (∫⁻ z, ENNReal.ofReal (Real.exp (-(n : ℝ)*z)) ∂(N x : Measure ℝ)) +
        (∫⁻ z, ENNReal.ofReal (Real.exp (-(n : ℝ)*z)) ∂(D : Measure ℝ)))
      atTop (nhds (∫⁻ z, ENNReal.ofReal (Real.exp (-(n : ℝ)*z)) ∂(B : Measure ℝ))))
    (u : ℝ) (hu : (B : Measure ℝ) {u} = 0) :
    Tendsto (fun x => ((N x : Measure ℝ) (Ioi u)).toReal) atTop
      (nhds (((B : Measure ℝ) (Ioi u)).toReal - ((D : Measure ℝ) (Ioi u)).toReal)) ∧
    0 ≤ ((B : Measure ℝ) (Ioi u)).toReal - ((D : Measure ℝ) (Ioi u)).toReal := by
  let M : ℝ → FiniteMeasure ℝ := fun x => N x + D
  have hm : ∀ᶠ x in atTop, (M x).mass ≤ C + D.mass := by
    filter_upwards [hmass] with x hx
    have he : (M x).mass = (N x).mass + D.mass := by
      change (((N x : Measure ℝ) + (D : Measure ℝ)) univ).toNNReal =
        ((N x : Measure ℝ) univ).toNNReal + ((D : Measure ℝ) univ).toNNReal
      rw [Measure.add_apply, ENNReal.toNNReal_add (measure_ne_top _ _) (measure_ne_top _ _)]
    rw [he]
    exact add_le_add hx le_rfl
  have hS : ∀ᶠ x in atTop, (M x : Measure ℝ) (Iio 0) = 0 := by
    filter_upwards [hs] with x hx
    change ((N x : Measure ℝ) + (D : Measure ℝ)) (Iio 0) = 0
    rw [Measure.add_apply, hx, hD, add_zero]
  have hLt (n : ℕ) : Tendsto
      (fun x => ∫⁻ z, ENNReal.ofReal (Real.exp (-(n : ℝ)*z)) ∂(M x : Measure ℝ))
      atTop (nhds (∫⁻ z, ENNReal.ofReal (Real.exp (-(n : ℝ)*z)) ∂(B : Measure ℝ))) := by
    simpa only [M, FiniteMeasure.toMeasure_add, lintegral_add_measure] using hL n
  have hT := Kyprianou.Ch05.WorkerF.compactifiedLaplaceTailLimit
    M B (C+D.mass) hm hS hB hLt u hu
  have h := hT.sub_const (((D : Measure ℝ) (Ioi u)).toReal)
  have hN : Tendsto (fun x => ((N x : Measure ℝ) (Ioi u)).toReal) atTop
      (nhds (((B : Measure ℝ) (Ioi u)).toReal - ((D : Measure ℝ) (Ioi u)).toReal)) := by
    apply h.congr
    intro x
    change (((N x : Measure ℝ) + (D : Measure ℝ)) (Ioi u)).toReal -
        ((D : Measure ℝ) (Ioi u)).toReal = _
    rw [Measure.add_apply, ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)]
    ring
  exact ⟨hN, ge_of_tendsto hN (Eventually.of_forall fun _ => ENNReal.toReal_nonneg)⟩
