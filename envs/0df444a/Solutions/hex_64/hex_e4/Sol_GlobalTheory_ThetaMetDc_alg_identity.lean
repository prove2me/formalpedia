-- Prove2me | solution 1 for GlobalTheory.ThetaMetDc.alg_identity
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T13:10:56.591837+00:00
-- url     : https://prove2.me/submissions/96e80a61-601e-44ea-8b7b-5bb928b9aaac

import Mathlib
import Definitions.hex_fd.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ReQuad
import Definitions.hex_b8.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PeriodMapFlatDerivative
import Definitions.hex_19.hex_70.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_QuadraticFormFderivComplex

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe GlobalTheory.ThetaMet
open scoped Real ContDiff
noncomputable section
open GlobalTheory GlobalTheory.ThetaMetDc
namespace GlobalTheory.ThetaMetDc
theorem _root_.solution {g : ℕ} (p y a b r dq : Fin g → ℝ) (Y X x' : Fin g → Fin g → ℝ)
    (hY : ∀ i j, Y i j = Y j i) (hX : ∀ i j, X i j = X j i)
    (hy : ∀ k, y k = ∑ j, p j * Y j k)
    (hd : ∀ k, ∑ j, (p j * x' j k + Y j k * a j) = r k)
    (hc : ∀ k, r k = ∑ j, (p j * x' j k + X j k * b j) + dq k) :
    ∑ i, (p i * r i + y i * a i) =
      ∑ i, (p i * ∑ k, (X i k * b k + p k * x' i k) + (∑ k, X i k * p k) * b i) +
        2 * ∑ i, p i * dq i := by
  have hd' : ∀ j, ∑ i, Y i j * a i = r j - ∑ i, p i * x' i j := fun j => by
    rw [← hd j, Finset.sum_add_distrib]; ring
  have e1 : ∑ i, y i * a i = ∑ j, p j * r j - ∑ j, ∑ i, p j * (p i * x' i j) := by
    calc ∑ i, y i * a i = ∑ i, ∑ j, p j * Y j i * a i :=
          Finset.sum_congr rfl fun i _ => by rw [hy, Finset.sum_mul]
      _ = ∑ j, ∑ i, p j * (Y i j * a i) := by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by rw [hY]; ring
      _ = ∑ j, p j * (r j - ∑ i, p i * x' i j) :=
          Finset.sum_congr rfl fun j _ => by rw [← Finset.mul_sum, hd' j]
      _ = _ := by simp only [mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
  have e2 : ∑ j, p j * r j = ∑ j, ∑ i, p j * (p i * x' i j) + ∑ j, ∑ i, p j * (X i j * b i) +
      ∑ j, p j * dq j := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hc j, mul_add, Finset.mul_sum, ← Finset.sum_add_distrib]
    congr 1
    exact Finset.sum_congr rfl fun i _ => by ring
  have eA : ∑ j, ∑ i, p j * (p i * x' i j) = ∑ i, ∑ k, p i * (p k * x' i k) := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => by ring
  have eC : ∑ j, ∑ i, p j * (X i j * b i) = ∑ i, ∑ k, p i * (X i k * b k) :=
    Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by rw [hX]
  have e3 : ∑ i, (∑ k, X i k * p k) * b i = ∑ i, ∑ k, p i * (X i k * b k) := by
    simp only [Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ => by rw [hX]; ring
  have e4 : ∑ i, p i * ∑ k, (X i k * b k + p k * x' i k) =
      ∑ i, ∑ k, p i * (X i k * b k) + ∑ i, ∑ k, p i * (p k * x' i k) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ => by ring
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, e1, e3, e4, e2, eA, eC]
  ring
end GlobalTheory.ThetaMetDc
