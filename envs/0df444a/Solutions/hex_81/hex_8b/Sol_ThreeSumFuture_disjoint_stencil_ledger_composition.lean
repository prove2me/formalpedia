-- Prove2me | solution 1 for ThreeSumFuture.disjoint_stencil_ledger_composition
-- status  : ACCEPTED   (prove)
-- author  : @Gonçalo Perdigão
-- created : 2026-11-28T23:20:06.160016+00:00
-- url     : https://prove2.me/submissions/4f91ba08-158f-4e66-8da2-551111f1bb0f

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Ring

open scoped BigOperators

theorem solution {I : Type} [Fintype I] (bank query : I → ℝ) (a cap : ℝ)
    (ha : 1 ≤ a) (hcap : 0 ≤ cap) (hbank : ∀ i, 0 ≤ bank i)
    (hquery : ∀ i, query i ≤ (bank i) ^ a)
    (hshare : ∀ i, bank i ≤ cap * ∑ j, bank j) :
    (∑ i, query i) ≤ cap ^ (a - 1) * (∑ i, bank i) ^ a := by
  classical
  let T := ∑ i, bank i
  let b := a - 1
  have hT : 0 ≤ T := Finset.sum_nonneg (fun i _ => hbank i)
  have hb : 0 ≤ b := sub_nonneg.mpr ha
  have hpow {x : ℝ} (hx : 0 ≤ x) : x ^ a = x * x ^ b := by
    have h : a = 1 + b := by dsimp [b]; ring
    conv_lhs => rw [h, Real.rpow_add_of_nonneg hx zero_le_one hb, Real.rpow_one]
  change (∑ i, query i) ≤ cap ^ b * T ^ a
  calc
    (∑ i, query i) ≤ ∑ i, (bank i) ^ a :=
      Finset.sum_le_sum (fun i _ => hquery i)
    _ = ∑ i, bank i * (bank i) ^ b :=
      Finset.sum_congr rfl (fun i _ => hpow (hbank i))
    _ ≤ ∑ i, bank i * (cap * T) ^ b :=
      Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (hbank i) (hshare i) hb) (hbank i))
    _ = T * (cap * T) ^ b := (Finset.sum_mul _ _ _).symm
    _ = cap ^ b * T ^ a := by
      rw [Real.mul_rpow hcap hT, hpow hT]
      ring
