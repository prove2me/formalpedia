-- Prove2me | solution 1 for AutobidInapprox.seq_repeat
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T04:56:34.944163+00:00
-- url     : https://prove2.me/submissions/bcf171e5-981f-44b1-82f9-b0c4936f60bb

import Mathlib
import Definitions.hex_be.hex_2d.Def_AutobidInapprox_Sequence

noncomputable section
open Classical
open AutobidInapprox

namespace SRP

theorem sum_Icc_shift (g : ℕ → ℝ) (n : ℕ) :
    ∑ t ∈ Finset.Icc 1 n, g t = ∑ s ∈ Finset.range n, g (s + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_Icc_succ_top (by omega), ih, Finset.sum_range_succ]

theorem sum_range_mod (f : ℕ → ℝ) (T k : ℕ) :
    ∑ s ∈ Finset.range (k * T), f (s % T) = k * ∑ s ∈ Finset.range T, f s := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.succ_mul, Finset.sum_range_add, ih]
    have : ∑ x ∈ Finset.range T, f ((k * T + x) % T) = ∑ x ∈ Finset.range T, f x := by
      refine Finset.sum_congr rfl fun x hx => ?_
      rw [Finset.mem_range] at hx
      congr 1
      rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hx]
    rw [this]; push_cast; ring

theorem sum_repeat (g : ℕ → ℝ) (T k : ℕ) :
    ∑ t ∈ Finset.Icc 1 (k * T), g ((t - 1) % T + 1) = k * ∑ t ∈ Finset.Icc 1 T, g t := by
  rw [sum_Icc_shift, sum_Icc_shift]
  simp only [Nat.add_sub_cancel]
  exact sum_range_mod (fun s => g (s + 1)) T k

theorem avg_repeat (g : ℕ → ℝ) (T k : ℕ) (hk : 1 ≤ k) :
    (1 / ((k * T : ℕ) : ℝ)) * ∑ t ∈ Finset.Icc 1 (k * T), g ((t - 1) % T + 1) =
      (1 / (T : ℝ)) * ∑ t ∈ Finset.Icc 1 T, g t := by
  rw [sum_repeat]
  have hk' : (k : ℝ) ≠ 0 := by exact_mod_cast (show k ≠ 0 by omega)
  push_cast
  rcases Nat.eq_zero_or_pos T with hT | hT
  · subst hT; simp
  · have hT' : (T : ℝ) ≠ 0 := by exact_mod_cast hT.ne'
    field_simp

end SRP

theorem solution {N S : Type} [Fintype N] [Fintype S] (I : Instance N S) (T k : ℕ) (hk : 1 ≤ k)
    (β : ℝ) (m : ℕ → N → ℝ) (x : ℕ → N → S → ℝ) (h : I.IsSecondPriceSeq T β m x) :
    I.IsSecondPriceSeq (k * T) β (fun t => m ((t - 1) % T + 1)) (fun t => x ((t - 1) % T + 1)) ∧
      I.seqRevenue (k * T) (fun t => m ((t - 1) % T + 1)) (fun t => x ((t - 1) % T + 1)) =
        I.seqRevenue T m x ∧
      I.seqWelfare (k * T) (fun t => x ((t - 1) % T + 1)) = I.seqWelfare T x := by
  obtain ⟨hT, hA, hR⟩ := h
  refine ⟨⟨?_, fun t _ => ?_, fun i => ?_⟩, ?_, ?_⟩
  · nlinarith
  · apply hA
    rw [Finset.mem_Icc]
    exact ⟨by omega, by have := Nat.mod_lt (t - 1) (show 0 < T by omega); omega⟩
  · rw [SRP.avg_repeat (fun t => ∑ j, x t i j * I.val i j) T k hk,
      SRP.avg_repeat (fun t => ∑ j, x t i j * I.highestOther (m t) i j) T k hk]
    exact hR i
  · unfold Instance.seqRevenue
    exact SRP.avg_repeat (fun t => ∑ i, ∑ j, x t i j * I.highestOther (m t) i j) T k hk
  · unfold Instance.seqWelfare
    exact SRP.avg_repeat (fun t => ∑ i, ∑ j, x t i j * I.val i j) T k hk
