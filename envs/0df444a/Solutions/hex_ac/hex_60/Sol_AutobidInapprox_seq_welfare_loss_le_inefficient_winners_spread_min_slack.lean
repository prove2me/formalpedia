-- Prove2me | solution 1 for AutobidInapprox.seq_welfare_loss_le_inefficient_winners_spread_min_slack
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T14:43:05.104061+00:00
-- url     : https://prove2.me/submissions/a9fdfe0d-16fe-4319-8f7a-94c7537d2ec5

import Mathlib
import Definitions.hex_20.hex_f4.Def_AutobidInapprox_Objectives
import Definitions.hex_be.hex_2d.Def_AutobidInapprox_Sequence
import Theorems.hex_f5.hex_36.Thm_AutobidInapprox_seq_welfare_loss_eq

noncomputable section
open Classical
open AutobidInapprox

theorem solution {N S : Type} [Fintype N] [Fintype S]
    [Nonempty N] (I : Instance N S) (hv : ∀ i j, 0 ≤ I.val i j) (T : ℕ) (β : ℝ)
    (m : ℕ → N → ℝ) (x : ℕ → N → S → ℝ) (hseq : I.IsSecondPriceSeq T β m x) (κ : ℝ)
    (hκ1 : 1 ≤ κ) (hκ : ∀ t ∈ Finset.Icc 1 T, ∀ i i', m t i ≤ κ * m t i') :
    κ * (I.optAllocWelfare - I.seqWelfare T x) ≤
      (κ - 1) * ∑ i, (if ∃ t ∈ Finset.Icc 1 T, ∃ j, 0 < x t i j ∧
          I.val i j < Finset.univ.sup' Finset.univ_nonempty (fun i' => I.val i' j)
        then (1 / (T : ℝ)) * ∑ t ∈ Finset.Icc 1 T, ∑ j, x t i j * I.val i j +
          min β ((I.M - 1) * ((1 / (T : ℝ)) * ∑ t ∈ Finset.Icc 1 T, ∑ j, x t i j * I.val i j))
        else 0) := by
  obtain ⟨hT, hauc, hros⟩ := hseq
  have hx : ∀ t ∈ Finset.Icc 1 T, IsAllocation (x t) := fun t ht =>
    ⟨(hauc t ht).2.1, (hauc t ht).2.2.2⟩
  have hTpos : (0 : ℝ) ≤ 1 / (T : ℝ) := by positivity
  have h1T : 1 ∈ Finset.Icc 1 T := Finset.mem_Icc.2 ⟨le_rfl, hT⟩
  have i0 : N := Classical.arbitrary N
  have hM0 : 0 ≤ κ - 1 := by linarith
  have hp0 : ∀ t i j, 0 ≤ I.highestOther (m t) i j := fun t i j =>
    (Finset.le_fold_max 0).2 (Or.inl le_rfl)
  set F : ℕ → N → S → ℝ := fun t i j =>
    if I.val i j < Finset.univ.sup' Finset.univ_nonempty (fun i' => I.val i' j)
    then x t i j * I.highestOther (m t) i j else 0 with hF
  -- Step 1: per-share charging with the cap
  have hstep : κ * (I.optAllocWelfare - I.seqWelfare T x) ≤
      (κ - 1) * ((1 / (T : ℝ)) * ∑ t ∈ Finset.Icc 1 T, ∑ i, ∑ j, F t i j) := by
    rw [seq_welfare_loss_eq I T hT x hx]
    have hinner : ∀ t ∈ Finset.Icc 1 T, κ * ∑ j, ∑ i,
        x t i j * (Finset.univ.sup' Finset.univ_nonempty (fun i' => I.val i' j) - I.val i j) ≤
        (κ - 1) * ∑ i, ∑ j, F t i j := by
      intro t ht
      have hm := (hauc t ht).1
      have hxt := (hauc t ht).2.1
      have htop := (hauc t ht).2.2.1
      rw [Finset.sum_comm, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ => ?_
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_le_sum fun j _ => ?_
      simp only [hF]
      set vb := Finset.univ.sup' Finset.univ_nonempty (fun i' => I.val i' j) with hvb
      have hle : I.val i j ≤ vb := Finset.le_sup' (fun i' => I.val i' j) (Finset.mem_univ i)
      split_ifs with hlt
      · rcases (hxt i j).1.lt_or_eq with hpos | hz
        · obtain ⟨i', -, hi'⟩ :=
            Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun i' => I.val i' j)
          rw [← hvb] at hi'
          have hne : i' ≠ i := by rintro rfl; rw [hi'] at hlt; exact lt_irrefl _ hlt
          have hbid : I.bid (m t) i' j ≤ I.highestOther (m t) i j :=
            (Finset.le_fold_max (I.bid (m t) i' j)).2
              (Or.inr ⟨i', Finset.mem_erase.2 ⟨hne, Finset.mem_univ _⟩, le_rfl⟩)
          have htopi := htop i j hpos i'
          unfold Instance.bid at hbid htopi
          have h1 : vb ≤ I.highestOther (m t) i j := by
            rw [hi']; nlinarith [(hm i').1, hv i' j]
          have h2 : vb ≤ κ * I.val i j := by
            by_contra hcon
            push Not at hcon
            have hm' : 0 < m t i' := by linarith [(hm i').1]
            have h3 : m t i' * (κ * I.val i j) < m t i' * vb := mul_lt_mul_of_pos_left hcon hm'
            have h4 : m t i * I.val i j ≤ κ * m t i' * I.val i j :=
              mul_le_mul_of_nonneg_right (hκ t ht i i') (hv i j)
            rw [hi'] at h3
            nlinarith
          have key : κ * (vb - I.val i j) ≤ (κ - 1) * I.highestOther (m t) i j := by
            nlinarith
          calc κ * (x t i j * (vb - I.val i j)) = x t i j * (κ * (vb - I.val i j)) := by ring
            _ ≤ x t i j * ((κ - 1) * I.highestOther (m t) i j) :=
              mul_le_mul_of_nonneg_left key (hxt i j).1
            _ = (κ - 1) * (x t i j * I.highestOther (m t) i j) := by ring
        · rw [← hz]; simp
      · have : vb = I.val i j := le_antisymm (not_lt.1 hlt) hle
        rw [this, sub_self, mul_zero, mul_zero, mul_zero]
    calc κ * ((1 / (T : ℝ)) * ∑ t ∈ Finset.Icc 1 T, ∑ j, ∑ i,
          x t i j * (Finset.univ.sup' Finset.univ_nonempty (fun i' => I.val i' j) - I.val i j))
        = (1 / (T : ℝ)) * ∑ t ∈ Finset.Icc 1 T, κ * ∑ j, ∑ i,
          x t i j * (Finset.univ.sup' Finset.univ_nonempty (fun i' => I.val i' j) - I.val i j) := by
          rw [← Finset.mul_sum]; ring
      _ ≤ (1 / (T : ℝ)) * ∑ t ∈ Finset.Icc 1 T, (κ - 1) * ∑ i, ∑ j, F t i j :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum hinner) hTpos
      _ = (κ - 1) * ((1 / (T : ℝ)) * ∑ t ∈ Finset.Icc 1 T, ∑ i, ∑ j, F t i j) := by
          rw [← Finset.mul_sum]; ring
  -- Step 2: time-average RoS for the inefficient winners
  have hW : (1 / (T : ℝ)) * ∑ t ∈ Finset.Icc 1 T, ∑ i, ∑ j, F t i j ≤
      ∑ i, (if ∃ t ∈ Finset.Icc 1 T, ∃ j, 0 < x t i j ∧
          I.val i j < Finset.univ.sup' Finset.univ_nonempty (fun i' => I.val i' j)
        then (1 / (T : ℝ)) * ∑ t ∈ Finset.Icc 1 T, ∑ j, x t i j * I.val i j +
          min β ((I.M - 1) * ((1 / (T : ℝ)) * ∑ t ∈ Finset.Icc 1 T, ∑ j, x t i j * I.val i j))
        else 0) := by
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    split_ifs with hex
    · have h1 : ∑ t ∈ Finset.Icc 1 T, ∑ j, F t i j ≤
          ∑ t ∈ Finset.Icc 1 T, ∑ j, x t i j * I.highestOther (m t) i j := by
        refine Finset.sum_le_sum fun t ht => Finset.sum_le_sum fun j _ => ?_
        simp only [hF]
        split_ifs
        · exact le_rfl
        · exact mul_nonneg ((hauc t ht).2.1 i j).1 (hp0 t i j)
      have hterm : ∀ t ∈ Finset.Icc 1 T, ∀ j,
          x t i j * I.highestOther (m t) i j ≤ I.M * (x t i j * I.val i j) := by
        intro t ht j
        obtain ⟨hm, hx', htop, -⟩ := hauc t ht
        rcases (hx' i j).1.lt_or_eq with hpos | h0
        · have hb : 0 ≤ I.bid (m t) i j := by
            unfold Instance.bid; exact mul_nonneg (by linarith [(hm i).1]) (hv i j)
          have hho : I.highestOther (m t) i j ≤ I.bid (m t) i j :=
            (Finset.fold_max_le _).2 ⟨hb, fun i' _ => htop i j hpos i'⟩
          have hbM : I.bid (m t) i j ≤ I.M * I.val i j := by
            unfold Instance.bid; exact mul_le_mul_of_nonneg_right (hm i).2 (hv i j)
          have := mul_le_mul_of_nonneg_left (hho.trans hbM) (hx' i j).1
          linarith
        · rw [← h0]; simp
      have hPM : (1 / (T : ℝ)) * ∑ t ∈ Finset.Icc 1 T, ∑ j, x t i j * I.highestOther (m t) i j ≤
          I.M * ((1 / (T : ℝ)) * ∑ t ∈ Finset.Icc 1 T, ∑ j, x t i j * I.val i j) := by
        rw [mul_left_comm]
        apply mul_le_mul_of_nonneg_left _ hTpos
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun t ht => ?_
        rw [Finset.mul_sum]
        exact Finset.sum_le_sum fun j _ => hterm t ht j
      have := hros i
      have hF1 := mul_le_mul_of_nonneg_left h1 hTpos
      have hmin : (1 / (T : ℝ)) * ∑ t ∈ Finset.Icc 1 T, ∑ j, x t i j * I.highestOther (m t) i j -
          (1 / (T : ℝ)) * ∑ t ∈ Finset.Icc 1 T, ∑ j, x t i j * I.val i j ≤
          min β ((I.M - 1) * ((1 / (T : ℝ)) * ∑ t ∈ Finset.Icc 1 T, ∑ j, x t i j * I.val i j)) :=
        le_min (by linarith) (by linarith)
      linarith
    · push Not at hex
      refine le_of_eq ?_
      rw [Finset.sum_eq_zero fun t ht => Finset.sum_eq_zero fun j _ => ?_, mul_zero]
      simp only [hF]
      split_ifs with hlt
      · have : x t i j = 0 := le_antisymm
          (not_lt.1 fun h => absurd hlt (not_lt.2 (hex t ht j h))) ((hauc t ht).2.1 i j).1
        rw [this, zero_mul]
      · rfl
  exact hstep.trans (mul_le_mul_of_nonneg_left hW hM0)
