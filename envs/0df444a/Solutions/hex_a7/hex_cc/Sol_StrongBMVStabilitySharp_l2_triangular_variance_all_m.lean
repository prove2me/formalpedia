-- Prove2me | solution 1 for StrongBMVStabilitySharp.l2_triangular_variance_all_m
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-12T06:50:29.128939+00:00
-- url     : https://prove2.me/submissions/4a0376f6-d5f4-4a49-8938-21442fcc0ef4

import Mathlib
import Definitions.hex_a6.hex_6e.Def_StrongBMVStabilitySharp_8ZYRMA
open StrongBMVStabilitySharp StrongBMVStabilitySharp.Mat2 StrongBMVStabilitySharp.Z5

theorem solution (m : Nat) (hm : m ≥ 1) :
    72 * (triM m * triS2 m - triS1 m * triS1 m)
      = ((m : Int) * (m : Int)) * (((m : Int) - 1) * ((m : Int) - 1)) * ((m : Int) - 2) * ((m : Int) + 1) := by
  have h0 : ∀ (k : Nat) (c : Int), 2 * sumInt k (fun i => c - (i:Int)) = 2 * k * c - k * (k - 1) := by
    intro k c
    induction k with
    | zero => simp [sumInt]
    | succ n ih => simp only [sumInt]; push_cast; nlinarith [ih]
  have h1 : ∀ (k : Nat) (c : Int), 6 * sumInt k (fun i => (c - (i:Int)) * (i:Int)) = 3 * c * k * (k - 1) - (k - 1) * k * (2 * k - 1) := by
    intro k c
    induction k with
    | zero => simp [sumInt]
    | succ n ih => simp only [sumInt]; push_cast; nlinarith [ih]
  have h2 : ∀ (k : Nat) (c : Int), 12 * sumInt k (fun i => (c - (i:Int)) * ((i:Int) * (i:Int))) = 2 * c * (k - 1) * k * (2 * k - 1) - 3 * (k - 1)^2 * k^2 := by
    intro k c
    induction k with
    | zero => simp [sumInt]
    | succ n ih => simp only [sumInt]; push_cast; nlinarith [ih]
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  have cong : ∀ (n : Nat) (f g : Nat → Int), (∀ i, i < n → f i = g i) → sumInt n f = sumInt n g := by
    intro n f g h
    induction n with
    | zero => rfl
    | succ n ih => simp only [sumInt]; rw [ih (fun i hi => h i (by omega)), h n (by omega)]
  have a0 : triM (k+1) = sumInt k (fun i => (k:Int) - i) := by
    unfold triM; apply cong; intro i hi; simp; omega
  have a1 : triS1 (k+1) = sumInt k (fun i => ((k:Int) - i) * (i:Int)) := by
    unfold triS1; apply cong; intro i hi; simp; left; omega
  have a2 : triS2 (k+1) = sumInt k (fun i => ((k:Int) - i) * ((i:Int) * (i:Int))) := by
    unfold triS2; apply cong; intro i hi; simp; left; omega
  rw [a0, a1, a2]
  have x0 := h0 k k
  have x1 := h1 k k
  have x2 := h2 k k
  generalize sumInt k (fun i => (k:Int) - i) = A at *
  generalize sumInt k (fun i => ((k:Int) - i) * (i:Int)) = B at *
  generalize sumInt k (fun i => ((k:Int) - i) * ((i:Int) * (i:Int))) = C at *
  push_cast
  linear_combination (3*(12*C))*x0 + (3*(2*(k:Int)*k - k*(k-1)))*x2 - (2*(6*B + (3*(k:Int)*k*(k-1) - (k-1)*k*(2*k-1))))*x1
