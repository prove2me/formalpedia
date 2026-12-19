-- Prove2me | solution 1 for AutobidInapprox.single_minded_optimal
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T08:03:50.780877+00:00
-- url     : https://prove2.me/submissions/160c2fba-f03a-403e-89b9-c0c67ea56101

import Mathlib
import Definitions.hex_20.hex_f4.Def_AutobidInapprox_Objectives

noncomputable section
open Classical
open AutobidInapprox

theorem solution {N S : Type} [Fintype N] [Fintype S] [Nonempty N]
    (I : Instance N S) (hv : ∀ i j, 0 ≤ I.val i j) (hNR : I.NoReserve)
    (hsm : ∀ i, ∃ j0, ∀ j, j ≠ j0 → I.val i j = 0) (m : N → ℝ) (x : N → S → ℝ)
    (heq : I.IsEquilibrium m x) :
    I.welfare x = I.optAllocWelfare := by
  obtain ⟨hm, hx, htop, hfull, hros, -⟩ := heq
  have heff : ∀ i j, I.effReserve i j = 0 := fun i j => by
    unfold Instance.effReserve; rw [hNR.1 j, hNR.2 i j]; simp
  have hho0 : ∀ i j, 0 ≤ I.highestOther m i j := fun i j =>
    (Finset.le_fold_max 0).2 (Or.inl le_rfl)
  have hprice : ∀ i j, I.price m i j = I.highestOther m i j := fun i j => by
    unfold Instance.price; rw [heff]; exact max_eq_right (hho0 i j)
  have hfull1 : ∀ j, ∑ i, x i j = 1 := by
    intro j
    rcases (hfull j).1.lt_or_eq with hlt | h1
    · exfalso
      obtain ⟨i0, -, hi0⟩ := Finset.exists_max_image Finset.univ (fun i => I.bid m i j)
        Finset.univ_nonempty
      have := ((hfull j).2 hlt i0 (fun i' => hi0 i' (Finset.mem_univ _))).1
      rw [heff] at this; exact lt_irrefl _ this
    · exact h1
  have hex : ∀ j, ∃ i, ∀ i', I.val i' j ≤ I.val i j := fun j => by
    obtain ⟨i', -, hi'⟩ := Finset.exists_max_image Finset.univ (fun i => I.val i j)
      Finset.univ_nonempty
    exact ⟨i', fun i'' => hi' i'' (Finset.mem_univ _)⟩
  choose istar hstar using hex
  set V : ℝ := ∑ j, I.val (istar j) j with hV
  have hbd : ∀ y : N → S → ℝ, IsAllocation y → I.welfare y ≤ V := by
    intro y hy
    unfold Instance.welfare
    rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun j _ => ?_
    calc ∑ i, y i j * I.val i j ≤ ∑ i, y i j * I.val (istar j) j :=
          Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hstar j i) (hy.1 i j).1
      _ = I.val (istar j) j := by rw [← Finset.sum_mul, hy.2 j, one_mul]
  have hxalloc : IsAllocation x := ⟨hx, hfull1⟩
  -- key: every winner of an item has the top value for it
  have hwin : ∀ w j, 0 < x w j → I.val (istar j) j ≤ I.val w j := by
    intro w j hpos
    rcases (hv (istar j) j).lt_or_eq with hvpos | hv0
    · -- the top value is positive, so w values j and j is its only valued item
      have ht := (htop w j hpos).1 (istar j)
      unfold Instance.bid at ht
      have hbpos : 0 < m (istar j) * I.val (istar j) j :=
        mul_pos (by linarith [(hm (istar j)).1]) hvpos
      have hwpos : 0 < I.val w j := by
        by_contra hle; push Not at hle
        have : m w * I.val w j ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos (by linarith [(hm w).1]) hle
        linarith
      obtain ⟨j0, hj0⟩ := hsm w
      have hjj0 : j = j0 := by
        by_contra hne; rw [hj0 j hne] at hwpos; exact lt_irrefl _ hwpos
      by_cases hw : w = istar j
      · rw [hw]
      · -- w pays at least the top value per unit of j, and has no other value
        have hb : I.bid m (istar j) j ≤ I.highestOther m w j :=
          (Finset.le_fold_max _).2 (Or.inr ⟨istar j, Finset.mem_erase.2 ⟨fun h => hw h.symm,
            Finset.mem_univ _⟩, le_rfl⟩)
        have hbv : I.val (istar j) j ≤ I.bid m (istar j) j := by
          unfold Instance.bid; nlinarith [(hm (istar j)).1, hv (istar j) j]
        have hR := hros w
        have hval : ∑ j', x w j' * I.val w j' = x w j * I.val w j := by
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j), Finset.sum_eq_zero]
          · ring
          · intro j' hj'
            rw [hj0 j' (by rw [← hjj0]; exact Finset.ne_of_mem_erase hj'), mul_zero]
        have hpay : x w j * I.price m w j ≤ ∑ j', x w j' * I.price m w j' :=
          Finset.single_le_sum (f := fun j' => x w j' * I.price m w j')
            (fun j' _ => mul_nonneg (hx w j').1 (by rw [hprice]; exact hho0 w j'))
            (Finset.mem_univ j)
        rw [hprice] at hpay
        have h1 : x w j * I.val (istar j) j ≤ x w j * I.val w j := by
          have := mul_le_mul_of_nonneg_left (hbv.trans hb) (hx w j).1
          linarith
        exact le_of_mul_le_mul_left h1 hpos
    · rw [← hv0]; exact hv w j
  -- hence Wel(x) ≥ V
  have hWV : V ≤ I.welfare x := by
    unfold Instance.welfare
    rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun j _ => ?_
    calc I.val (istar j) j = ∑ i, x i j * I.val (istar j) j := by
          rw [← Finset.sum_mul, hfull1 j, one_mul]
      _ ≤ ∑ i, x i j * I.val i j := by
          refine Finset.sum_le_sum fun i _ => ?_
          rcases (hx i j).1.lt_or_eq with hpos | h0
          · exact mul_le_mul_of_nonneg_left (hwin i j hpos) (hx i j).1
          · rw [← h0]; simp
  have hOPT : I.optAllocWelfare ≤ V := by
    apply csSup_le
    · exact ⟨_, ⟨x, hxalloc, rfl⟩⟩
    · rintro w ⟨y, hy, rfl⟩; exact hbd y hy
  have hle : I.welfare x ≤ I.optAllocWelfare :=
    le_csSup ⟨V, by rintro w ⟨y, hy, rfl⟩; exact hbd y hy⟩ ⟨x, hxalloc, rfl⟩
  linarith
