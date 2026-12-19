-- Prove2me | solution 1 for AutobidInapprox.seq_poa_two_strict
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T06:48:02.800981+00:00
-- url     : https://prove2.me/submissions/217702b8-ca0f-41e6-af53-67269784df00

import Mathlib
import Definitions.hex_20.hex_f4.Def_AutobidInapprox_Objectives
import Definitions.hex_be.hex_2d.Def_AutobidInapprox_Sequence

noncomputable section
open Classical
open AutobidInapprox

namespace SPTS

theorem split_at {N : Type} [Fintype N] (f : N → ℝ) (i0 : N) :
    ∑ w, f w = f i0 + ∑ w, (if w = i0 then 0 else f w) := by
  have h : ∀ w, f w = (if w = i0 then f w else 0) + (if w = i0 then 0 else f w) := by
    intro w; split_ifs <;> simp
  calc ∑ w, f w = ∑ w, ((if w = i0 then f w else 0) + (if w = i0 then 0 else f w)) :=
        Finset.sum_congr rfl fun w _ => h w
    _ = ∑ w, (if w = i0 then f w else 0) + ∑ w, (if w = i0 then 0 else f w) :=
        Finset.sum_add_distrib
    _ = f i0 + ∑ w, (if w = i0 then 0 else f w) := by
        rw [Finset.sum_ite_eq']; simp

variable {N S : Type} [Fintype N] [Fintype S]

/-- Welfare of the top-value bidders. -/
def Aq (I : Instance N S) (istar : S → N) (xx : N → S → ℝ) : ℝ :=
  ∑ j, xx (istar j) j * I.val (istar j) j

/-- Welfare of the other winners. -/
def Bq (I : Instance N S) (istar : S → N) (xx : N → S → ℝ) : ℝ :=
  ∑ j, ∑ w, (if w = istar j then 0 else xx w j * I.val w j)

/-- Payments of the other winners. -/
def Pq (I : Instance N S) (istar : S → N) (mm : N → ℝ) (xx : N → S → ℝ) : ℝ :=
  ∑ j, ∑ w, (if w = istar j then 0 else xx w j * I.highestOther mm w j)

theorem round (I : Instance N S) (hv : ∀ i j, 0 ≤ I.val i j) (istar : S → N)
    (mm : N → ℝ) (xx : N → S → ℝ) (hm : ∀ i, 1 ≤ mm i) (hx : ∀ i j, 0 ≤ xx i j)
    (htop : ∀ i j, 0 < xx i j → I.IsTopBid mm i j) (hfull : ∀ j, ∑ i, xx i j = 1) :
    (∑ i, ∑ j, xx i j * I.val i j = Aq I istar xx + Bq I istar xx) ∧ 0 ≤ Bq I istar xx ∧
    Pq I istar mm xx ≤ ∑ i, ∑ j, xx i j * I.highestOther mm i j ∧
    ∑ j, I.val (istar j) j ≤ Aq I istar xx + Pq I istar mm xx ∧
    (Bq I istar xx = 0 → Pq I istar mm xx = 0) := by
  have hho0 : ∀ i j, 0 ≤ I.highestOther mm i j := fun i j =>
    (Finset.le_fold_max 0).2 (Or.inl le_rfl)
  have hBj0 : ∀ j, 0 ≤ ∑ w, (if w = istar j then 0 else xx w j * I.val w j) := fun j =>
    Finset.sum_nonneg fun w _ => by
      split_ifs
      · exact le_rfl
      · exact mul_nonneg (hx w j) (hv w j)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [Finset.sum_comm]
    unfold Aq Bq
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => split_at (fun w => xx w j * I.val w j) (istar j)
  · exact Finset.sum_nonneg fun j _ => hBj0 j
  · unfold Pq
    rw [Finset.sum_comm (f := fun i j => xx i j * I.highestOther mm i j)]
    refine Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun w _ => ?_
    split_ifs
    · exact mul_nonneg (hx w j) (hho0 w j)
    · exact le_rfl
  · unfold Aq Pq
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun j _ => ?_
    have hbid : ∀ w, w ≠ istar j → I.val (istar j) j ≤ I.highestOther mm w j := by
      intro w hw
      have hb : I.bid mm (istar j) j ≤ I.highestOther mm w j :=
        (Finset.le_fold_max _).2 (Or.inr ⟨istar j, Finset.mem_erase.2 ⟨fun h => hw h.symm,
          Finset.mem_univ _⟩, le_rfl⟩)
      have hbv : I.val (istar j) j ≤ I.bid mm (istar j) j := by
        unfold Instance.bid
        nlinarith [hm (istar j), hv (istar j) j]
      linarith
    calc I.val (istar j) j = ∑ w, xx w j * I.val (istar j) j := by
          rw [← Finset.sum_mul, hfull j, one_mul]
      _ = xx (istar j) j * I.val (istar j) j +
          ∑ w, (if w = istar j then 0 else xx w j * I.val (istar j) j) :=
        split_at (fun w => xx w j * I.val (istar j) j) (istar j)
      _ ≤ _ := by
        apply add_le_add le_rfl
        refine Finset.sum_le_sum fun w _ => ?_
        split_ifs with hw
        · exact le_rfl
        · exact mul_le_mul_of_nonneg_left (hbid w hw) (hx w j)
  · intro hB
    unfold Bq at hB
    have hBj := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => hBj0 j)).1 hB
    unfold Pq
    refine Finset.sum_eq_zero fun j _ => ?_
    have hterm := (Finset.sum_eq_zero_iff_of_nonneg (fun w _ => by
      show 0 ≤ (if w = istar j then 0 else xx w j * I.val w j)
      split_ifs
      · exact le_rfl
      · exact mul_nonneg (hx w j) (hv w j))).1 (hBj j (Finset.mem_univ _))
    refine Finset.sum_eq_zero fun w _ => ?_
    split_ifs with hw
    · rfl
    · have hw0 := hterm w (Finset.mem_univ _)
      rw [if_neg hw] at hw0
      rcases (hx w j).lt_or_eq with hxpos | hx0
      · have hvw : I.val w j = 0 := by
          rcases mul_eq_zero.1 hw0 with h | h
          · linarith
          · exact h
        have htw := htop w j hxpos
        have hho : I.highestOther mm w j ≤ 0 := by
          refine (Finset.fold_max_le _).2 ⟨le_rfl, fun i' _ => ?_⟩
          have := htw i'
          unfold Instance.bid at this ⊢
          rw [hvw, mul_zero] at this
          exact this
        have : I.highestOther mm w j = 0 := le_antisymm hho (hho0 w j)
        rw [this, mul_zero]
      · rw [← hx0, zero_mul]

end SPTS

open SPTS

theorem solution {N S : Type} [Fintype N] [Fintype S] [Nonempty N]
    (I : Instance N S) (hv : ∀ i j, 0 ≤ I.val i j) (T : ℕ)
    (m : ℕ → N → ℝ) (x : ℕ → N → S → ℝ) (hseq : I.IsSecondPriceSeq T 0 m x)
    (hpos : 0 < I.optAllocWelfare) :
    I.optAllocWelfare < 2 * I.seqWelfare T x := by
  obtain ⟨hT, hauc, hros⟩ := hseq
  have hTpos : (0 : ℝ) < T := by exact_mod_cast hT
  have hex : ∀ j, ∃ i, ∀ i', I.val i' j ≤ I.val i j := fun j => by
    obtain ⟨i', -, hi'⟩ := Finset.exists_max_image Finset.univ (fun i => I.val i j)
      Finset.univ_nonempty
    exact ⟨i', fun i'' => hi' i'' (Finset.mem_univ _)⟩
  choose istar hstar using hex
  set V : ℝ := ∑ j, I.val (istar j) j with hV
  -- (1) OPT ≤ V
  have hopt : I.optAllocWelfare ≤ V := by
    apply csSup_le
    · exact ⟨_, ⟨fun i j => if i = Classical.arbitrary N then 1 else 0,
        ⟨fun i j => by dsimp only; split_ifs <;> norm_num, fun j => by simp⟩, rfl⟩⟩
    · rintro w ⟨y, hy, rfl⟩
      unfold Instance.welfare
      rw [Finset.sum_comm]
      refine Finset.sum_le_sum fun j _ => ?_
      calc ∑ i, y i j * I.val i j ≤ ∑ i, y i j * I.val (istar j) j :=
            Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hstar j i) (hy.1 i j).1
        _ = I.val (istar j) j := by rw [← Finset.sum_mul, hy.2 j, one_mul]
  -- per-round facts
  have hr : ∀ t ∈ Finset.Icc 1 T, _ := fun t ht => by
    obtain ⟨hm, hx, htop, hfull⟩ := hauc t ht
    exact round I hv istar (m t) (x t) (fun i => (hm i).1) (fun i j => (hx i j).1) htop hfull
  set W : ℝ := ∑ t ∈ Finset.Icc 1 T, ∑ i, ∑ j, x t i j * I.val i j with hW
  set Pay : ℝ := ∑ t ∈ Finset.Icc 1 T, ∑ i, ∑ j, x t i j * I.highestOther (m t) i j with hPay
  have hseqW : I.seqWelfare T x = (1 / (T : ℝ)) * W := rfl
  -- (2) time-average RoS summed over autobidders: Pay ≤ W
  have hPayW : Pay ≤ W := by
    have h1 : ∀ i, ∑ t ∈ Finset.Icc 1 T, ∑ j, x t i j * I.highestOther (m t) i j ≤
        ∑ t ∈ Finset.Icc 1 T, ∑ j, x t i j * I.val i j := by
      intro i
      have := hros i
      have hT' : (0 : ℝ) < 1 / (T : ℝ) := by positivity
      rw [sub_zero] at this
      exact le_of_mul_le_mul_left this hT'
    have hW' : W = ∑ i, ∑ t ∈ Finset.Icc 1 T, ∑ j, x t i j * I.val i j := by
      rw [hW, Finset.sum_comm]
    have hP' : Pay = ∑ i, ∑ t ∈ Finset.Icc 1 T, ∑ j, x t i j * I.highestOther (m t) i j := by
      rw [hPay, Finset.sum_comm]
    rw [hW', hP']
    exact Finset.sum_le_sum fun i _ => h1 i
  -- (3) aggregate
  set Asum : ℝ := ∑ t ∈ Finset.Icc 1 T, Aq I istar (x t) with hAsum
  set Bsum : ℝ := ∑ t ∈ Finset.Icc 1 T, Bq I istar (x t) with hBsum
  set Psum : ℝ := ∑ t ∈ Finset.Icc 1 T, Pq I istar (m t) (x t) with hPsum
  have hWAB : W = Asum + Bsum := by
    rw [hW, hAsum, hBsum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun t ht => (hr t ht).1
  have hPP : Psum ≤ Pay := Finset.sum_le_sum fun t ht => (hr t ht).2.2.1
  have hTV : (T : ℝ) * V ≤ Asum + Psum := by
    have : ∑ t ∈ Finset.Icc 1 T, V ≤ ∑ t ∈ Finset.Icc 1 T,
        (Aq I istar (x t) + Pq I istar (m t) (x t)) :=
      Finset.sum_le_sum fun t ht => (hr t ht).2.2.2.1
    rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul,
      Finset.sum_add_distrib] at this
    exact this
  have hB0 : 0 ≤ Bsum := Finset.sum_nonneg fun t ht => (hr t ht).2.1
  rw [hseqW]
  have hgoal : (T : ℝ) * I.optAllocWelfare < 2 * W := by
    rcases hB0.lt_or_eq with hBpos | hBz
    · nlinarith
    · have hBt : ∀ t ∈ Finset.Icc 1 T, Bq I istar (x t) = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun t ht => (hr t ht).2.1).1 hBz.symm
      have hPz : Psum = 0 := Finset.sum_eq_zero fun t ht => (hr t ht).2.2.2.2 (hBt t ht)
      have hTVW : (T : ℝ) * V ≤ W := by linarith
      have hWpos : 0 < W := by nlinarith
      nlinarith
  rw [show 2 * (1 / (T : ℝ) * W) = (2 * W) / T by ring, lt_div_iff₀ hTpos]
  linarith
