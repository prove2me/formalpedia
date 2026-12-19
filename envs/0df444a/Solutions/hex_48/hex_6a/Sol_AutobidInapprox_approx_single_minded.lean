-- Prove2me | solution 1 for AutobidInapprox.approx_single_minded
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T08:08:52.243975+00:00
-- url     : https://prove2.me/submissions/87c9ad53-549c-4f2d-9162-3976096d18d0

import Mathlib
import Definitions.hex_93.hex_c4.Def_AutobidInapprox_ApproxEquilibrium
import Definitions.hex_20.hex_f4.Def_AutobidInapprox_Objectives

noncomputable section
open Classical
open AutobidInapprox

theorem solution {N S : Type} [Fintype N] [Fintype S] [Nonempty N]
    (I : Instance N S) (hV : I.Valid) (hsm : ∀ i, ∃ j0, ∀ j, j ≠ j0 → I.val i j = 0)
    (β : ℝ) (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) (m : N → ℝ) (x y : N → S → ℝ)
    (heq : I.IsApproxEquilibrium β m x) (hy : IsAllocation y) :
    (1 - β) * I.welfare y ≤ I.welfare x := by
  obtain ⟨hm, hx, htop, hfull1, hros, -⟩ := heq
  have hv : ∀ i j, 0 ≤ I.val i j := hV.1
  have h1β : 0 ≤ 1 - β := by linarith
  have hho0 : ∀ i j, 0 ≤ I.highestOther m i j := fun i j =>
    (Finset.le_fold_max 0).2 (Or.inl le_rfl)
  have hex : ∀ j, ∃ i, ∀ i', I.val i' j ≤ I.val i j := fun j => by
    obtain ⟨i', -, hi'⟩ := Finset.exists_max_image Finset.univ (fun i => I.val i j)
      Finset.univ_nonempty
    exact ⟨i', fun i'' => hi' i'' (Finset.mem_univ _)⟩
  choose istar hstar using hex
  set V : ℝ := ∑ j, I.val (istar j) j with hVdef
  have hbd : I.welfare y ≤ V := by
    unfold Instance.welfare
    rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun j _ => ?_
    calc ∑ i, y i j * I.val i j ≤ ∑ i, y i j * I.val (istar j) j :=
          Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hstar j i) (hy.1 i j).1
      _ = I.val (istar j) j := by rw [← Finset.sum_mul, hy.2 j, one_mul]
  -- every winner has at least a (1 - β) fraction of the top value
  have hwin : ∀ w j, 0 < x w j → (1 - β) * I.val (istar j) j ≤ I.val w j := by
    intro w j hpos
    by_cases hw : w = istar j
    · rw [hw]; nlinarith [hv (istar j) j]
    rcases (hv (istar j) j).lt_or_eq with hvpos | hv0
    · rcases h1β.lt_or_eq with h1βpos | h1β0
      · have ht := htop w j hpos (istar j)
        unfold Instance.bid at ht
        have hbpos : 0 < (1 - β) * (m (istar j) * I.val (istar j) j) :=
          mul_pos h1βpos (mul_pos (by linarith [(hm (istar j)).1]) hvpos)
        have hwpos : 0 < I.val w j := by
          by_contra hle; push Not at hle
          have : m w * I.val w j ≤ 0 :=
            mul_nonpos_of_nonneg_of_nonpos (by linarith [(hm w).1]) hle
          linarith
        obtain ⟨j0, hj0⟩ := hsm w
        have hjj0 : j = j0 := by
          by_contra hne; rw [hj0 j hne] at hwpos; exact lt_irrefl _ hwpos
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
        have hpay : x w j * I.highestOther m w j ≤ ∑ j', x w j' * I.highestOther m w j' :=
          Finset.single_le_sum (f := fun j' => x w j' * I.highestOther m w j')
            (fun j' _ => mul_nonneg (hx w j').1 (hho0 w j')) (Finset.mem_univ j)
        have h1 : x w j * ((1 - β) * I.val (istar j) j) ≤ x w j * I.val w j := by
          have e := mul_le_mul_of_nonneg_left (hbv.trans hb) (hx w j).1
          have e2 := mul_le_mul_of_nonneg_left (e.trans hpay) h1β
          nlinarith
        exact le_of_mul_le_mul_left h1 hpos
      · rw [← h1β0, zero_mul]; exact hv w j
    · rw [← hv0, mul_zero]; exact hv w j
  have hWV : (1 - β) * V ≤ I.welfare x := by
    unfold Instance.welfare
    rw [Finset.sum_comm, hVdef, Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    calc (1 - β) * I.val (istar j) j = ∑ i, x i j * ((1 - β) * I.val (istar j) j) := by
          rw [← Finset.sum_mul, hfull1 j, one_mul]
      _ ≤ ∑ i, x i j * I.val i j := by
          refine Finset.sum_le_sum fun i _ => ?_
          rcases (hx i j).1.lt_or_eq with hpos | h0
          · exact mul_le_mul_of_nonneg_left (hwin i j hpos) (hx i j).1
          · rw [← h0]; simp
  nlinarith [mul_le_mul_of_nonneg_left hbd h1β]
