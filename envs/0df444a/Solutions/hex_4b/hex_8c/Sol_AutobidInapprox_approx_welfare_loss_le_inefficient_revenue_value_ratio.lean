-- Prove2me | solution 1 for AutobidInapprox.approx_welfare_loss_le_inefficient_revenue_value_ratio
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T13:37:53.358955+00:00
-- url     : https://prove2.me/submissions/e717dfd5-45bf-4d9a-b860-c0da7751b3f7

import Mathlib
import Definitions.hex_93.hex_c4.Def_AutobidInapprox_ApproxEquilibrium
import Definitions.hex_20.hex_f4.Def_AutobidInapprox_Objectives
import Theorems.hex_58.hex_67.Thm_AutobidInapprox_opt_alloc_welfare_eq

noncomputable section
open Classical
open AutobidInapprox

theorem solution {N S : Type} [Fintype N] [Fintype S] [Nonempty N]
    (I : Instance N S) (hv : ∀ i j, 0 ≤ I.val i j) (β : ℝ) (hβ1 : β < 1)
    (m : N → ℝ) (x : N → S → ℝ) (heq : I.IsApproxEquilibrium β m x)
    (ρ : ℝ) (hρ1 : 1 ≤ ρ) (hρ : ∀ i i' j, 0 < I.val i j → I.val i' j ≤ ρ * I.val i j) :
    ρ * (I.optAllocWelfare - I.welfare x) ≤
      (ρ - 1) * ∑ i, ∑ j, (if I.val i j < Finset.univ.sup' Finset.univ_nonempty (fun i' => I.val i' j)
        then x i j * I.highestOther m i j else 0) := by
  obtain ⟨hm, hx, htop, hfull, -, -⟩ := heq
  rw [opt_alloc_welfare_eq]
  set vmax : S → ℝ := fun j => Finset.univ.sup' Finset.univ_nonempty (fun i => I.val i j)
    with hvmax
  have hle_vmax : ∀ i j, I.val i j ≤ vmax j := fun i j =>
    Finset.le_sup' (fun i => I.val i j) (Finset.mem_univ i)
  have hex : ∀ j, ∃ i, vmax j = I.val i j := fun j => by
    obtain ⟨i', -, hi'⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun i => I.val i j)
    exact ⟨i', hi'⟩
  choose istar hstar using hex
  have hρ0 : 0 ≤ ρ - 1 := by linarith
  have h1b : 0 < 1 - β := by linarith
  have hpair : ∀ j w, ρ * (x w j * (vmax j - I.val w j)) ≤
      (ρ - 1) * (if I.val w j < vmax j then x w j * I.highestOther m w j else 0) := by
    intro j w
    have hho0 : 0 ≤ I.highestOther m w j := (Finset.le_fold_max _).2 (Or.inl le_rfl)
    split_ifs with hlt
    · rcases (hx w j).1.lt_or_eq with hpos | h0
      · have hw : w ≠ istar j := by
          intro h; rw [h, ← hstar j] at hlt; exact lt_irrefl _ hlt
        have hbid : vmax j ≤ I.highestOther m w j := by
          have hb : I.bid m (istar j) j ≤ I.highestOther m w j :=
            (Finset.le_fold_max _).2 (Or.inr ⟨istar j, Finset.mem_erase.2 ⟨fun h => hw h.symm,
              Finset.mem_univ _⟩, le_rfl⟩)
          have hbv : I.val (istar j) j ≤ I.bid m (istar j) j := by
            unfold Instance.bid
            nlinarith [(hm (istar j)).1, hv (istar j) j]
          rw [hstar j]; linarith
        have hvr : vmax j ≤ ρ * I.val w j := by
          rcases (hv w j).lt_or_eq with hwpos | hw0
          · rw [hstar j]; exact hρ w (istar j) j hwpos
          · have ht := htop w j hpos (istar j)
            unfold Instance.bid at ht
            rw [← hw0, mul_zero] at ht
            have h1 : m (istar j) * I.val (istar j) j ≤ 0 := by nlinarith
            have h2 : I.val (istar j) j ≤ 0 := by nlinarith [(hm (istar j)).1, hv (istar j) j]
            rw [hstar j, ← hw0, mul_zero]; exact h2
        have hxp := hpos.le
        have h3 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hbid hxp) hρ0
        have h4 := mul_le_mul_of_nonneg_left hvr hxp
        nlinarith
      · rw [← h0]; simp
    · have he : I.val w j = vmax j := le_antisymm (hle_vmax w j) (not_lt.1 hlt)
      rw [he]; simp
  have hL : ∑ j, vmax j - I.welfare x = ∑ j, ∑ w, x w j * (vmax j - I.val w j) := by
    unfold Instance.welfare
    rw [Finset.sum_comm (f := fun i j => x i j * I.val i j), ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    have : vmax j = ∑ w, x w j * vmax j := by rw [← Finset.sum_mul, hfull j, one_mul]
    rw [this, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [← this]; ring
  rw [hL, Finset.sum_comm (f := fun i j => if I.val i j < vmax j then x i j * I.highestOther m i j
    else 0), Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [Finset.mul_sum, Finset.mul_sum]
  exact Finset.sum_le_sum fun w _ => hpair j w
