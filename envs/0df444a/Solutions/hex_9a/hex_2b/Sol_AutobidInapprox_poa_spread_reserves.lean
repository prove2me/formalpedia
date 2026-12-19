-- Prove2me | solution 1 for AutobidInapprox.poa_spread_reserves
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T13:51:49.822336+00:00
-- url     : https://prove2.me/submissions/1303b539-31da-4df6-a485-09cbc644d147

import Mathlib
import Definitions.hex_a1.hex_49.Def_AutobidInapprox_Model
import Definitions.hex_20.hex_f4.Def_AutobidInapprox_Objectives
import Theorems.hex_58.hex_67.Thm_AutobidInapprox_opt_alloc_welfare_eq

noncomputable section
open Classical
open AutobidInapprox

theorem solution {N S : Type} [Fintype N] [Fintype S] [Nonempty N]
    (I : Instance N S) (hv : ∀ i j, 0 ≤ I.val i j) (m : N → ℝ) (x : N → S → ℝ)
    (heq : I.IsEquilibrium m x) (hfull : ∀ j, ∑ i, x i j = 1) (κ : ℝ) (hκ1 : 1 ≤ κ)
    (hκ : ∀ i i', m i ≤ κ * m i') :
    κ * (I.optAllocWelfare - I.welfare x) ≤ (κ - 1) * I.revenue m x ∧
      κ * I.optAllocWelfare ≤ (2 * κ - 1) * I.welfare x := by
  obtain ⟨hm, hx, htop, -, hros, -⟩ := heq
  rw [opt_alloc_welfare_eq]
  set vmax : S → ℝ := fun j => Finset.univ.sup' Finset.univ_nonempty (fun i => I.val i j)
    with hvmax
  have hle_vmax : ∀ i j, I.val i j ≤ vmax j := fun i j =>
    Finset.le_sup' (fun i => I.val i j) (Finset.mem_univ i)
  have hex : ∀ j, ∃ i, vmax j = I.val i j := fun j => by
    obtain ⟨i', -, hi'⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun i => I.val i j)
    exact ⟨i', hi'⟩
  choose istar hstar using hex
  have hκ0 : 0 ≤ κ - 1 := by linarith
  have hp0 : ∀ i j, 0 ≤ I.price m i j := fun i j =>
    le_trans ((Finset.le_fold_max _).2 (Or.inl le_rfl)) (le_max_right _ _)
  have hpair : ∀ j w, κ * (x w j * (vmax j - I.val w j)) ≤
      (κ - 1) * (x w j * I.price m w j) := by
    intro j w
    rcases (hx w j).1.lt_or_eq with hpos | h0
    · by_cases hw : w = istar j
      · rw [hw, ← hstar j, sub_self, mul_zero, mul_zero]
        exact mul_nonneg hκ0 (mul_nonneg (hx _ j).1 (hp0 _ j))
      · have hbid : m (istar j) * vmax j ≤ I.price m w j := by
          have hb : I.bid m (istar j) j ≤ I.highestOther m w j :=
            (Finset.le_fold_max _).2 (Or.inr ⟨istar j, Finset.mem_erase.2 ⟨fun h => hw h.symm,
              Finset.mem_univ _⟩, le_rfl⟩)
          rw [hstar j]
          exact le_trans hb (le_max_right _ _)
        have hvr : vmax j ≤ κ * I.val w j := by
          have ht := (htop w j hpos).1 (istar j)
          unfold Instance.bid at ht
          have hk := hκ w (istar j)
          have hms : 1 ≤ m (istar j) := (hm (istar j)).1
          rw [← hstar j] at ht
          have h1 : m (istar j) * vmax j ≤ κ * m (istar j) * I.val w j := by
            nlinarith [hv w j]
          nlinarith [hv w j]
        have hvm : vmax j ≤ m (istar j) * vmax j := by
          have : 0 ≤ vmax j := le_trans (hv w j) (hle_vmax w j)
          nlinarith [(hm (istar j)).1]
        have hxp := hpos.le
        have h3 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hvm.trans hbid) hxp) hκ0
        have h4 := mul_le_mul_of_nonneg_left hvr hxp
        nlinarith
    · rw [← h0]; simp
  have hL : ∑ j, vmax j - I.welfare x = ∑ j, ∑ w, x w j * (vmax j - I.val w j) := by
    unfold Instance.welfare
    rw [Finset.sum_comm (f := fun i j => x i j * I.val i j), ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    have : vmax j = ∑ w, x w j * vmax j := by rw [← Finset.sum_mul, hfull j, one_mul]
    rw [this, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [← this]; ring
  have hR : I.revenue m x = ∑ j, ∑ w, x w j * I.price m w j := by
    unfold Instance.revenue
    rw [Finset.sum_comm]
  have h1 : κ * (∑ j, vmax j - I.welfare x) ≤ (κ - 1) * I.revenue m x := by
    rw [hL, hR, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_le_sum fun w _ => hpair j w
  refine ⟨h1, ?_⟩
  have hRW : I.revenue m x ≤ I.welfare x := by
    unfold Instance.revenue Instance.welfare
    exact Finset.sum_le_sum fun i _ => hros i
  have h2 := mul_le_mul_of_nonneg_left hRW hκ0
  nlinarith
