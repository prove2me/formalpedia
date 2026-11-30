-- Prove2me | solution 1 for Kyprianou.Ch06.killedMeshRewardExponentRatio
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-29T15:29:31.827317+00:00
-- url     : https://prove2.me/submissions/2b5db52e-f70b-4bd3-ba0b-d6a61e1ef3dc

import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.Analysis.SpecificLimits.Basic
open MeasureTheory Set
open scoped ENNReal
set_option autoImplicit false

/-- Geometric survival with a killed multiplicative reward yields the discrete exponent ratio. -/
theorem solution {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) (S : Nat → Set Omega) (W : Nat → Omega → ENNReal)
    (hS : ∀ n, MeasurableSet (S n)) (hAnti : Antitone S)
    (hW : ∀ n, Measurable (W n))
    (p r : ENNReal) (hp : p ≤ 1) (hr : r < 1)
    (hMarginal : ∀ n, (∫⁻ w in S n, W n w ∂P) = r^n)
    (hNext : ∀ n, (∫⁻ w in S (n+1), W n w ∂P) = p*r^n) :
    (∫⁻ w, ∑' n : Nat, (S n \ S (n+1)).indicator (W n) w ∂P) =
      (1-p)/(1-r) := by
  have hD (n : Nat) :
      (∫⁻ w in S n \ S (n+1), W n w ∂P) = (1-p)*r^n := by
    have h := lintegral_inter_add_sdiff (μ := P) (W n) (S n) (hS (n+1))
    rw [inter_eq_right.mpr (hAnti (Nat.le_succ n)), hNext n,hMarginal n] at h
    have hfin : p*r^n ≠ ⊤ := ENNReal.mul_ne_top
      (ne_top_of_le_ne_top ENNReal.one_ne_top hp)
      (ENNReal.pow_ne_top (ne_top_of_lt (hr.trans ENNReal.one_lt_top)))
    apply (ENNReal.add_left_inj hfin).mp
    rw [add_comm, h, ← add_mul, tsub_add_cancel_of_le hp,one_mul]
  rw [lintegral_tsum (fun n => ((hW n).indicator ((hS n).diff (hS (n+1)))).aemeasurable)]
  simp only [lintegral_indicator ((hS _).diff (hS _)), hD]
  rw [ENNReal.tsum_mul_left,ENNReal.tsum_geometric,div_eq_mul_inv]
