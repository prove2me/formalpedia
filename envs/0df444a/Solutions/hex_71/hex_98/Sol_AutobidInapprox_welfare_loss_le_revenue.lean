-- Prove2me | solution 1 for AutobidInapprox.welfare_loss_le_revenue
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T06:59:07.902082+00:00
-- url     : https://prove2.me/submissions/5f44c54f-a292-42db-9321-90c0b8bb8ba2

import Mathlib
import Definitions.hex_20.hex_f4.Def_AutobidInapprox_Objectives

noncomputable section
open Classical
open AutobidInapprox

theorem solution {N S : Type} [Fintype N] [Fintype S] [Nonempty N]
    (I : Instance N S) (hv : ∀ i j, 0 ≤ I.val i j) (hNR : I.NoReserve) (m : N → ℝ)
    (x : N → S → ℝ) (heq : I.IsEquilibrium m x) :
    I.optAllocWelfare - I.welfare x ≤ I.revenue m x ∧ I.revenue m x ≤ I.welfare x := by
  obtain ⟨hm, hx, htop, hfull, hros, -⟩ := heq
  have heff : ∀ i j, I.effReserve i j = 0 := fun i j => by
    unfold Instance.effReserve; rw [hNR.1 j, hNR.2 i j]; simp
  have hho0 : ∀ i j, 0 ≤ I.highestOther m i j := fun i j =>
    (Finset.le_fold_max 0).2 (Or.inl le_rfl)
  have hprice : ∀ i j, I.price m i j = I.highestOther m i j := fun i j => by
    unfold Instance.price; rw [heff]; exact max_eq_right (hho0 i j)
  -- every item is fully allocated
  have hfull1 : ∀ j, ∑ i, x i j = 1 := by
    intro j
    rcases (hfull j).1.lt_or_eq with hlt | h1
    · exfalso
      obtain ⟨i0, -, hi0⟩ := Finset.exists_max_image Finset.univ (fun i => I.bid m i j)
        Finset.univ_nonempty
      have := ((hfull j).2 hlt i0 (fun i' => hi0 i' (Finset.mem_univ _))).1
      rw [heff] at this; exact lt_irrefl _ this
    · exact h1
  -- the top value of each item
  set vmax : S → ℝ := fun j => Finset.univ.sup' Finset.univ_nonempty (fun i => I.val i j)
    with hvmax
  have hle_vmax : ∀ i j, I.val i j ≤ vmax j := fun i j =>
    Finset.le_sup' (fun i => I.val i j) (Finset.mem_univ i)
  -- (1) every allocation has welfare at most Σ_j vmax j
  have hopt : I.optAllocWelfare ≤ ∑ j, vmax j := by
    apply csSup_le
    · exact ⟨_, ⟨fun i j => if i = Classical.arbitrary N then 1 else 0,
        ⟨fun i j => by dsimp only; split_ifs <;> norm_num, fun j => by simp⟩, rfl⟩⟩
    · rintro w ⟨y, hy, rfl⟩
      unfold Instance.welfare
      rw [Finset.sum_comm]
      refine Finset.sum_le_sum fun j _ => ?_
      calc ∑ i, y i j * I.val i j ≤ ∑ i, y i j * vmax j :=
            Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hle_vmax i j) (hy.1 i j).1
        _ = vmax j := by rw [← Finset.sum_mul, hy.2 j, one_mul]
  -- (2) per item: vmax j ≤ Σ_w x_wj (v_wj + p_wj)
  have hitem : ∀ j, vmax j ≤ ∑ w, x w j * (I.val w j + I.highestOther m w j) := by
    intro j
    obtain ⟨i', -, hi'⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun i => I.val i j)
    have hvj : vmax j = I.val i' j := hi'
    calc vmax j = ∑ w, x w j * vmax j := by rw [← Finset.sum_mul, hfull1 j, one_mul]
      _ ≤ ∑ w, x w j * (I.val w j + I.highestOther m w j) := by
        refine Finset.sum_le_sum fun w _ => ?_
        rcases (hx w j).1.lt_or_eq with hpos | h0
        · apply mul_le_mul_of_nonneg_left _ (hx w j).1
          by_cases hw : w = i'
          · subst hw; rw [hvj]; linarith [hho0 w j]
          · have hb : I.bid m i' j ≤ I.highestOther m w j :=
              (Finset.le_fold_max _).2 (Or.inr ⟨i', Finset.mem_erase.2 ⟨fun h => hw h.symm,
                Finset.mem_univ _⟩, le_rfl⟩)
            have hbv : I.val i' j ≤ I.bid m i' j := by
              unfold Instance.bid
              nlinarith [(hm i').1, hv i' j]
            rw [hvj]; linarith [hv w j]
        · rw [← h0]; simp
  -- (3) sum over items, then RoS
  have hrev : ∑ w, ∑ j, x w j * I.highestOther m w j ≤ I.welfare x := by
    unfold Instance.welfare
    refine Finset.sum_le_sum fun w _ => ?_
    have := hros w
    simp only [hprice] at this
    exact this
  have hsplit : ∑ j, ∑ w, x w j * (I.val w j + I.highestOther m w j) =
      I.welfare x + ∑ w, ∑ j, x w j * I.highestOther m w j := by
    unfold Instance.welfare
    rw [Finset.sum_comm]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  have hrevEq : I.revenue m x = ∑ w, ∑ j, x w j * I.highestOther m w j := by
    unfold Instance.revenue
    simp only [hprice]
  have hOPT : I.optAllocWelfare ≤ I.welfare x + ∑ w, ∑ j, x w j * I.highestOther m w j :=
    calc I.optAllocWelfare ≤ ∑ j, vmax j := hopt
      _ ≤ ∑ j, ∑ w, x w j * (I.val w j + I.highestOther m w j) :=
          Finset.sum_le_sum fun j _ => hitem j
      _ = I.welfare x + ∑ w, ∑ j, x w j * I.highestOther m w j := hsplit
  rw [hrevEq]
  exact ⟨by linarith, hrev⟩
