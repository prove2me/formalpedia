-- Prove2me | solution 1 for AutobidInapprox.seq_welfare_loss_le_inefficient_revenue_sharp
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T12:51:04.415922+00:00
-- url     : https://prove2.me/submissions/94a3564f-9690-4912-a6c6-a92f9bde01a2

import Mathlib
import Definitions.hex_20.hex_f4.Def_AutobidInapprox_Objectives
import Definitions.hex_be.hex_2d.Def_AutobidInapprox_Sequence
import Theorems.hex_14.hex_28.Thm_AutobidInapprox_welfare_loss_le_inefficient_revenue_sharp
import Theorems.hex_05.hex_10.Thm_AutobidInapprox_equilibrium_constant_seq

noncomputable section
open Classical
open AutobidInapprox

theorem solution (M : ℝ) (hM1 : 1 < M) (T : ℕ) (hT : 1 ≤ T) :
    ∃ (I : Instance (Fin 2) (Fin 2)) (m : ℕ → Fin 2 → ℝ) (x : ℕ → Fin 2 → Fin 2 → ℝ),
      I.M = M ∧ I.Valid ∧ I.NoReserve ∧ I.IsSecondPriceSeq T 0 m x ∧
      (1 / (T : ℝ)) * ∑ t ∈ Finset.Icc 1 T, ∑ i, ∑ j,
        (if I.val i j < Finset.univ.sup' Finset.univ_nonempty (fun i' => I.val i' j)
          then x t i j * I.highestOther (m t) i j else 0) = 1 ∧
      I.optAllocWelfare - I.seqWelfare T x = 1 - 1 / M := by
  obtain ⟨I, m, x, hIM, hV, hNR, heq, hrev, hloss⟩ :=
    welfare_loss_le_inefficient_revenue_sharp M hM1
  obtain ⟨hseq, -, hsw⟩ := equilibrium_constant_seq I hNR m x heq T hT 0 le_rfl
  refine ⟨I, fun _ => m, fun _ => x, hIM, hV, hNR, hseq, ?_, by rw [hsw]; exact hloss⟩
  have hT0 : (T : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have hp : ∀ i j, I.price m i j = I.highestOther m i j := by
    intro i j
    have he : I.effReserve i j = 0 := by
      simp [Instance.effReserve, hNR.1 j, hNR.2 i j]
    have hh : 0 ≤ I.highestOther m i j :=
      (Finset.le_fold_max _).2 (Or.inl le_rfl)
    unfold Instance.price
    rw [he, max_eq_right hh]
  have hC : ∑ i, ∑ j,
      (if I.val i j < Finset.univ.sup' Finset.univ_nonempty (fun i' => I.val i' j)
        then x i j * I.highestOther m i j else 0) = 1 := by
    rw [← hrev]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [hp]
  show (1 / (T : ℝ)) * ∑ t ∈ Finset.Icc 1 T, ∑ i, ∑ j,
      (if I.val i j < Finset.univ.sup' Finset.univ_nonempty (fun i' => I.val i' j)
        then x i j * I.highestOther m i j else 0) = 1
  rw [hC, Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]
  simp only [Nat.add_sub_cancel]
  field_simp
