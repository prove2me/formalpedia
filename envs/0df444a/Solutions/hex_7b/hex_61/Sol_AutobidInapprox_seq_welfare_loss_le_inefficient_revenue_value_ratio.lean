-- Prove2me | solution 1 for AutobidInapprox.seq_welfare_loss_le_inefficient_revenue_value_ratio
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T13:40:52.765432+00:00
-- url     : https://prove2.me/submissions/ae779ab0-c657-48e2-b0ee-349ba5f80bc7

import Mathlib
import Definitions.hex_20.hex_f4.Def_AutobidInapprox_Objectives
import Definitions.hex_be.hex_2d.Def_AutobidInapprox_Sequence
import Theorems.hex_58.hex_67.Thm_AutobidInapprox_opt_alloc_welfare_eq

noncomputable section
open Classical
open AutobidInapprox

namespace SWLIRV

theorem round_bound {N S : Type} [Fintype N] [Fintype S] [Nonempty N]
    (I : Instance N S) (hv : ∀ i j, 0 ≤ I.val i j) (m : N → ℝ) (x : N → S → ℝ)
    (hm : ∀ i, 1 ≤ m i) (hx : ∀ i j, 0 ≤ x i j)
    (htop : ∀ i j, 0 < x i j → ∀ i', I.bid m i' j ≤ I.bid m i j) (hfull : ∀ j, ∑ i, x i j = 1)
    (ρ : ℝ) (hρ1 : 1 ≤ ρ) (hρ : ∀ i i' j, 0 < I.val i j → I.val i' j ≤ ρ * I.val i j) :
    ρ * (∑ j, Finset.univ.sup' Finset.univ_nonempty (fun i => I.val i j) - I.welfare x) ≤
      (ρ - 1) * ∑ i, ∑ j,
        (if I.val i j < Finset.univ.sup' Finset.univ_nonempty (fun i' => I.val i' j)
          then x i j * I.highestOther m i j else 0) := by
  set vmax : S → ℝ := fun j => Finset.univ.sup' Finset.univ_nonempty (fun i => I.val i j)
    with hvmax
  have hle_vmax : ∀ i j, I.val i j ≤ vmax j := fun i j =>
    Finset.le_sup' (fun i => I.val i j) (Finset.mem_univ i)
  have hex : ∀ j, ∃ i, vmax j = I.val i j := fun j => by
    obtain ⟨i', -, hi'⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun i => I.val i j)
    exact ⟨i', hi'⟩
  choose istar hstar using hex
  have hρ0 : 0 ≤ ρ - 1 := by linarith
  have hpair : ∀ j w, ρ * (x w j * (vmax j - I.val w j)) ≤
      (ρ - 1) * (if I.val w j < vmax j then x w j * I.highestOther m w j else 0) := by
    intro j w
    split_ifs with hlt
    · rcases (hx w j).lt_or_eq with hpos | h0
      · have hw : w ≠ istar j := by
          intro h; rw [h, ← hstar j] at hlt; exact lt_irrefl _ hlt
        have hbid : vmax j ≤ I.highestOther m w j := by
          have hb : I.bid m (istar j) j ≤ I.highestOther m w j :=
            (Finset.le_fold_max _).2 (Or.inr ⟨istar j, Finset.mem_erase.2 ⟨fun h => hw h.symm,
              Finset.mem_univ _⟩, le_rfl⟩)
          have hbv : I.val (istar j) j ≤ I.bid m (istar j) j := by
            unfold Instance.bid
            nlinarith [hm (istar j), hv (istar j) j]
          rw [hstar j]; linarith
        have hvr : vmax j ≤ ρ * I.val w j := by
          rcases (hv w j).lt_or_eq with hwpos | hw0
          · rw [hstar j]; exact hρ w (istar j) j hwpos
          · have ht := htop w j hpos (istar j)
            unfold Instance.bid at ht
            rw [← hw0, mul_zero] at ht
            have h2 : I.val (istar j) j ≤ 0 := by nlinarith [hm (istar j), hv (istar j) j]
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

end SWLIRV

theorem solution {N S : Type} [Fintype N] [Fintype S] [Nonempty N]
    (I : Instance N S) (hv : ∀ i j, 0 ≤ I.val i j) (T : ℕ) (hT : 1 ≤ T)
    (m : ℕ → N → ℝ) (x : ℕ → N → S → ℝ) (hauc : I.IsAuctionSeq T m x) (ρ : ℝ) (hρ1 : 1 ≤ ρ)
    (hρ : ∀ i i' j, 0 < I.val i j → I.val i' j ≤ ρ * I.val i j) :
    ρ * (I.optAllocWelfare - I.seqWelfare T x) ≤
      (ρ - 1) * ((1 / (T : ℝ)) * ∑ t ∈ Finset.Icc 1 T, ∑ i, ∑ j,
        (if I.val i j < Finset.univ.sup' Finset.univ_nonempty (fun i' => I.val i' j)
          then x t i j * I.highestOther (m t) i j else 0)) := by
  rw [opt_alloc_welfare_eq]
  have hT0 : (0 : ℝ) < T := by exact_mod_cast hT
  have hcard : ((Finset.Icc 1 T).card : ℝ) = T := by simp
  have havg : ∀ c : ℝ, (1 / (T : ℝ)) * ∑ _t ∈ Finset.Icc 1 T, c = c := fun c => by
    rw [Finset.sum_const, nsmul_eq_mul, hcard]; field_simp
  set O := ∑ j, Finset.univ.sup' Finset.univ_nonempty (fun i => I.val i j) with hO
  have hW : I.seqWelfare T x = (1 / (T : ℝ)) * ∑ t ∈ Finset.Icc 1 T, I.welfare (x t) := rfl
  have hround : ∀ t ∈ Finset.Icc 1 T, ρ * (O - I.welfare (x t)) ≤
      (ρ - 1) * ∑ i, ∑ j,
        (if I.val i j < Finset.univ.sup' Finset.univ_nonempty (fun i' => I.val i' j)
          then x t i j * I.highestOther (m t) i j else 0) := by
    intro t ht
    obtain ⟨hm, hx, htop, hfull⟩ := hauc t ht
    exact SWLIRV.round_bound I hv (m t) (x t) (fun i => (hm i).1) (fun i j => (hx i j).1)
      htop hfull ρ hρ1 hρ
  have hsum := Finset.sum_le_sum hround
  have hsO : ∑ _t ∈ Finset.Icc 1 T, O = T * O := by rw [Finset.sum_const, nsmul_eq_mul, hcard]
  have hlhs : ρ * (O - I.seqWelfare T x) =
      (1 / (T : ℝ)) * ∑ t ∈ Finset.Icc 1 T, ρ * (O - I.welfare (x t)) := by
    rw [hW]
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.mul_sum]
    rw [hsO]
    field_simp
  rw [hlhs]
  have hT1 : 0 ≤ 1 / (T : ℝ) := by positivity
  calc (1 / (T : ℝ)) * ∑ t ∈ Finset.Icc 1 T, ρ * (O - I.welfare (x t))
      ≤ (1 / (T : ℝ)) * ∑ t ∈ Finset.Icc 1 T, (ρ - 1) * ∑ i, ∑ j,
        (if I.val i j < Finset.univ.sup' Finset.univ_nonempty (fun i' => I.val i' j)
          then x t i j * I.highestOther (m t) i j else 0) :=
        mul_le_mul_of_nonneg_left hsum hT1
    _ = _ := by rw [← Finset.mul_sum]; ring
