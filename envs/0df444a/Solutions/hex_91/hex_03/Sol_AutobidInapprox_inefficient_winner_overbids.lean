-- Prove2me | solution 1 for AutobidInapprox.inefficient_winner_overbids
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T10:32:17.232624+00:00
-- url     : https://prove2.me/submissions/3d7484fb-78f5-49d4-bf84-b8759371d4e0

import Mathlib
import Definitions.hex_20.hex_f4.Def_AutobidInapprox_Objectives

noncomputable section
open Classical
open AutobidInapprox

theorem solution {N S : Type} [Fintype N] [Fintype S] [Nonempty N]
    (I : Instance N S) (hv : ∀ i j, 0 ≤ I.val i j) (m : N → ℝ) (x : N → S → ℝ)
    (heq : I.IsEquilibrium m x) :
    (∀ i j, 0 < x i j →
      Finset.univ.sup' Finset.univ_nonempty (fun i' => I.val i' j) ≤ m i * I.val i j) ∧
    (∀ i j, 0 < x i j →
      I.val i j < Finset.univ.sup' Finset.univ_nonempty (fun i' => I.val i' j) →
      0 < I.val i j ∧ 1 < m i) := by
  obtain ⟨hm, -, htop, -⟩ := heq
  have hA : ∀ i j, 0 < x i j →
      Finset.univ.sup' Finset.univ_nonempty (fun i' => I.val i' j) ≤ m i * I.val i j := by
    intro i j hpos
    obtain ⟨i', -, hi'⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun i' => I.val i' j)
    rw [hi']
    have h := (htop i j hpos).1 i'
    unfold Instance.bid at h
    nlinarith [(hm i').1, hv i' j]
  refine ⟨hA, fun i j hpos hlt => ?_⟩
  have h := hA i j hpos
  have hvpos : 0 < I.val i j := by
    by_contra hcon
    have h0 : I.val i j = 0 := le_antisymm (not_lt.1 hcon) (hv i j)
    rw [h0, mul_zero] at h; rw [h0] at hlt; linarith
  refine ⟨hvpos, ?_⟩
  by_contra hcon
  push Not at hcon
  have : m i * I.val i j ≤ I.val i j := by nlinarith
  linarith
