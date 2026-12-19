-- Prove2me | solution 1 for AutobidInapprox.seq_poa_le_cap
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T07:15:15.473732+00:00
-- url     : https://prove2.me/submissions/9c72a8bc-3c01-4147-b8a2-ef4fee2078c1

import Mathlib
import Definitions.hex_20.hex_f4.Def_AutobidInapprox_Objectives
import Definitions.hex_be.hex_2d.Def_AutobidInapprox_Sequence
import Theorems.hex_58.hex_67.Thm_AutobidInapprox_opt_alloc_welfare_eq

noncomputable section
open Classical
open AutobidInapprox

namespace SPLC

/-- One round: the top values are at most `M` times the round welfare. -/
theorem round {N S : Type} [Fintype N] [Fintype S] [Nonempty N] (I : Instance N S)
    (hv : ∀ i j, 0 ≤ I.val i j) (mm : N → ℝ) (xx : N → S → ℝ)
    (hm : ∀ i, 1 ≤ mm i ∧ mm i ≤ I.M) (hx : ∀ i j, 0 ≤ xx i j)
    (htop : ∀ i j, 0 < xx i j → I.IsTopBid mm i j) (hfull : ∀ j, ∑ i, xx i j = 1) :
    ∑ j, Finset.univ.sup' Finset.univ_nonempty (fun i => I.val i j) ≤
      I.M * ∑ i, ∑ j, xx i j * I.val i j := by
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  obtain ⟨i', -, hi'⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun i => I.val i j)
  rw [hi']
  calc I.val i' j = ∑ i, xx i j * I.val i' j := by rw [← Finset.sum_mul, hfull j, one_mul]
    _ ≤ ∑ i, xx i j * (I.M * I.val i j) := by
        refine Finset.sum_le_sum fun i _ => ?_
        rcases (hx i j).lt_or_eq with hpos | h0
        · apply mul_le_mul_of_nonneg_left _ (hx i j)
          have ht := htop i j hpos i'
          unfold Instance.bid at ht
          nlinarith [(hm i').1, (hm i).2, hv i j, hv i' j]
        · rw [← h0]; simp
    _ = I.M * ∑ i, xx i j * I.val i j := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring

end SPLC

open SPLC

theorem solution {N S : Type} [Fintype N] [Fintype S] [Nonempty N]
    (I : Instance N S) (hv : ∀ i j, 0 ≤ I.val i j) (T : ℕ) (hT : 1 ≤ T)
    (m : ℕ → N → ℝ) (x : ℕ → N → S → ℝ) (hauc : I.IsAuctionSeq T m x) :
    I.optAllocWelfare ≤ I.M * I.seqWelfare T x := by
  have hTpos : (0 : ℝ) < T := by exact_mod_cast hT
  rw [opt_alloc_welfare_eq]
  set V := ∑ j, Finset.univ.sup' Finset.univ_nonempty (fun i => I.val i j) with hV
  have hsum : ∑ t ∈ Finset.Icc 1 T, V ≤
      ∑ t ∈ Finset.Icc 1 T, I.M * ∑ i, ∑ j, x t i j * I.val i j := by
    refine Finset.sum_le_sum fun t ht => ?_
    obtain ⟨hm, hx, htop, hfull⟩ := hauc t ht
    exact round I hv (m t) (x t) hm (fun i j => (hx i j).1) htop hfull
  rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul, ← Finset.mul_sum] at hsum
  unfold Instance.seqWelfare
  rw [show I.M * (1 / (T : ℝ) * ∑ t ∈ Finset.Icc 1 T, ∑ i, ∑ j, x t i j * I.val i j) =
      (I.M * ∑ t ∈ Finset.Icc 1 T, ∑ i, ∑ j, x t i j * I.val i j) / T by ring]
  rw [le_div_iff₀ hTpos]
  linarith
