-- Prove2me | solution 1 for Kyprianou.Ch05.WorkerF.creepingNearOneFiniteActivity
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T10:29:19.333634+00:00
-- url     : https://prove2.me/submissions/1420148c-b66c-4d69-85cf-e5fa04db55b7

import Theorems.hex_6c.hex_fc.Thm_Kyprianou_Ch05_WorkerF_potentialCumulativeZeroRight
import Theorems.hex_ef.hex_db.Thm_Kyprianou_Ch05_WorkerF_jumpKernelFiniteActivityBound
import Definitions.hex_d0.hex_4a.Def_Kyprianou_Ch05_FirstPassageObservables
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
open MeasureTheory Filter Set
open scoped NNReal ENNReal Topology
set_option autoImplicit false
open Kyprianou.Ch05

/-- Finite jump activity bounds the jump contribution by a constant times the cumulative potential. The mass balance and zero cumulative mass at the origin squeeze the creeping probability to one. -/
theorem solution
    (V Pi : Measure ℝ) [IsFiniteMeasure V] (eta : ℝ) (he : 0 ≤ eta)
    (p : ℝ → ℝ) (hp : ∀ x, 0 < x → 0 ≤ p x ∧ p x ≤ 1)
    (hV : V (Iic 0) = 0) (hPi : Pi (Ioi 0) ≠ ⊤)
    (hbal : ∀ x, 0 < x → ENNReal.ofReal (p x) +
      jumpPotentialKernel V Pi x (Ioi 0) (Icc 0 x) +
      ENNReal.ofReal eta * V (Iic x) = 1) :
    Tendsto p (nhdsWithin 0 (Ioi 0)) (nhds 1) := by
  have hlim := WorkerF.potentialCumulativeZeroRight V hV
  let l : ℝ := (Pi (Ioi 0)).toReal + eta
  have hLow : Tendsto (fun x : ℝ => 1-l*(V (Iic x)).toReal)
      (nhdsWithin 0 (Ioi 0)) (nhds 1) := by
    simpa using (hlim.const_mul l).const_sub 1
  apply hLow.squeeze' tendsto_const_nhds
  · filter_upwards [self_mem_nhdsWithin] with x hx
    have hx' : 0 < x := hx
    have hbound := WorkerF.jumpKernelFiniteActivityBound V Pi x
    have hle : jumpPotentialKernel V Pi x (Ioi 0) (Icc 0 x) ≤ Pi (Ioi 0)*V (Iic x) :=
      hbound.trans (by gcongr; exact Icc_subset_Iic_self)
    have hJfin := ne_top_of_le_ne_top (ENNReal.mul_ne_top hPi (measure_ne_top V _)) hle
    have hEfin : ENNReal.ofReal eta * V (Iic x) ≠ ⊤ :=
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top V (Iic x))
    have hR := congrArg ENNReal.toReal (hbal x hx')
    rw [ENNReal.toReal_add (ENNReal.add_ne_top.mpr ⟨ENNReal.ofReal_ne_top,hJfin⟩) hEfin,
      ENNReal.toReal_add ENNReal.ofReal_ne_top hJfin,ENNReal.toReal_ofReal (hp x hx').1,
      ENNReal.toReal_mul,ENNReal.toReal_ofReal he,ENNReal.toReal_one] at hR
    have hJ := ENNReal.toReal_mono (ENNReal.mul_ne_top hPi (measure_ne_top V _)) hle
    rw [ENNReal.toReal_mul] at hJ
    dsimp [l]
    rw [add_mul]
    linarith
  · filter_upwards [self_mem_nhdsWithin] with x hx
    exact (hp x hx).2
