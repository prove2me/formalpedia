-- Prove2me | solution 1 for Casey2026.lemma4
-- status  : ACCEPTED   (prove)
-- author  : @Max Petersen
-- created : 2026-12-11T00:19:24.282496+00:00
-- url     : https://prove2.me/submissions/60ae9b01-0cd7-4abe-afdd-e1a12703fdfc

import Definitions.hex_5b.hex_7d.Def_Casey2026_Defs
import Mathlib

set_option autoImplicit false

open Casey2026

theorem solution {V C : Type*} [Fintype V] [Fintype C] [DecidableEq C]
    (E : Election V C) (W : Finset C) : BPIPay E W ↔ BPI E W := by
  classical
  -- Helper: each payment to a committee member is at most maxPay over W.
  have hle_maxPay : ∀ (P : PaymentSystem V C) (S : Finset C) (i : V) (c : C),
      c ∈ S → P.pay i c ≤ maxPay P S i := by
    intro P S i c hc
    induction S using Finset.induction with
    | empty => simp at hc
    | insert a S ha ih =>
      unfold maxPay at ih ⊢
      rw [Finset.fold_insert ha]
      by_cases hca : c = a
      · subst hca; exact le_max_left _ _
      · have hcS : c ∈ S := by
          rw [Finset.mem_insert] at hc
          rcases hc with h | h
          · exact absurd h hca
          · exact h
        exact le_trans (ih hcS) (le_max_right _ _)
  -- Helper: maxPay is at most any bound dominating 0 and all payments on S.
  have hmaxPay_le : ∀ (P : PaymentSystem V C) (S : Finset C) (i : V) (K : ℚ),
      0 ≤ K → (∀ c ∈ S, P.pay i c ≤ K) → maxPay P S i ≤ K := by
    intro P S i K hK0 hK
    induction S using Finset.induction with
    | empty =>
      unfold maxPay
      simp only [Finset.fold_empty]
      exact hK0
    | insert a S ha ih =>
      unfold maxPay at ih ⊢
      rw [Finset.fold_insert ha]
      apply max_le _ (ih (fun c hc => hK c (Finset.mem_insert_of_mem hc)))
      exact hK a (Finset.mem_insert_self a S)
  have hpay_eq : ∀ (i : V) (c : C), (uniformBPI E W).pay i c
      = if c ∈ E.approves i ∩ W then 1 / ((sat E W i : ℚ) + 1) else 0 := fun i c => rfl
  constructor
  · -- BPIPay → BPI: for any supporting P, 1/(s_i+1) ≤ bpiPot P W i termwise.
    rintro ⟨P, hSupp, hPow⟩
    obtain ⟨hpay_nn, hrem_nn, hdis, hsum1, hout⟩ := hSupp
    intro c hcW
    refine lt_of_le_of_lt ?_ (hPow c hcW)
    apply Finset.sum_le_sum
    intro i _
    -- payments outside A_i ∩ W vanish
    have hpay_out : ∀ c, c ∉ E.approves i ∩ W → P.pay i c = 0 := by
      intro c hc
      rw [Finset.mem_inter] at hc
      by_cases hcW' : c ∈ W
      · have hca : c ∉ E.approves i := by
          intro ha; exact hc ⟨ha, hcW'⟩
        have hmem : c ∈ Finset.univ.filter (fun c => c ∉ E.approves i) := by
          rw [Finset.mem_filter]; exact ⟨Finset.mem_univ c, hca⟩
        have h0 := (Finset.sum_eq_zero_iff_of_nonneg
          (s := Finset.univ.filter (fun c => c ∉ E.approves i))
          (f := fun c => P.pay i c) (fun x _ => hpay_nn i x)).mp (hdis i)
        exact h0 c hmem
      · have h0 := (Finset.sum_eq_zero_iff_of_nonneg
          (s := (Finset.univ : Finset V)) (f := fun j => P.pay j c)
          (fun x _ => hpay_nn x c)).mp (hout c hcW')
        exact h0 i (Finset.mem_univ i)
    have hsum_eq : (∑ c, P.pay i c) = ∑ c ∈ E.approves i ∩ W, P.pay i c :=
      (Finset.sum_subset (Finset.subset_univ _)
        (fun c _ hc => hpay_out c hc)).symm
    have hbound : (∑ c, P.pay i c) ≤ (sat E W i : ℚ) * maxPay P W i := by
      rw [hsum_eq]
      have h1 : (∑ c ∈ E.approves i ∩ W, P.pay i c)
          ≤ (E.approves i ∩ W).card • maxPay P W i := by
        apply Finset.sum_le_card_nsmul
        intro c hc
        rw [Finset.mem_inter] at hc
        exact hle_maxPay P W i c hc.2
      have hcard : ((E.approves i ∩ W).card : ℚ) = (sat E W i : ℚ) := rfl
      rw [nsmul_eq_mul, hcard] at h1
      exact h1
    have hspos : (0 : ℚ) < (sat E W i : ℚ) + 1 := by positivity
    have hM1 : P.rem i ≤ bpiPot P W i := le_max_left _ _
    have hM2 : maxPay P W i ≤ bpiPot P W i := le_max_right _ _
    have hkey : (1 : ℚ) ≤ ((sat E W i : ℚ) + 1) * bpiPot P W i := by
      have hs_nn : (0 : ℚ) ≤ (sat E W i : ℚ) := by positivity
      have hMnn : (0 : ℚ) ≤ bpiPot P W i := le_trans (hrem_nn i) hM1
      calc (1 : ℚ) = P.rem i + ∑ c, P.pay i c := (hsum1 i).symm
        _ ≤ bpiPot P W i + (sat E W i : ℚ) * bpiPot P W i := by
            apply add_le_add hM1
            calc (∑ c, P.pay i c) ≤ (sat E W i : ℚ) * maxPay P W i := hbound
              _ ≤ (sat E W i : ℚ) * bpiPot P W i :=
                  mul_le_mul_of_nonneg_left hM2 hs_nn
        _ = ((sat E W i : ℚ) + 1) * bpiPot P W i := by ring
    have hgoal : (1 : ℚ) / ((sat E W i : ℚ) + 1) ≤ bpiPot P W i := by
      rw [div_le_iff₀ hspos]
      calc (1 : ℚ) ≤ ((sat E W i : ℚ) + 1) * bpiPot P W i := hkey
        _ = bpiPot P W i * ((sat E W i : ℚ) + 1) := by ring
    exact hgoal
  · -- BPI → BPIPay: the uniformBPI witness has bpiPot exactly 1/(s_i+1).
    intro hBPI
    refine ⟨uniformBPI E W, ?_, ?_⟩
    · refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · intro i c
        rw [hpay_eq i c]
        split_ifs <;> positivity
      · intro i
        show 0 ≤ (uniformBPI E W).rem i
        unfold uniformBPI
        positivity
      · intro i
        apply Finset.sum_eq_zero
        intro c hc
        rw [Finset.mem_filter] at hc
        rw [hpay_eq i c, if_neg]
        simp [hc.2]
      · intro i
        have hsum : (∑ c, (uniformBPI E W).pay i c)
            = (sat E W i : ℚ) * (1 / ((sat E W i : ℚ) + 1)) := by
          have hrw : (∑ c, (uniformBPI E W).pay i c)
              = ∑ c ∈ E.approves i ∩ W, (uniformBPI E W).pay i c :=
            (Finset.sum_subset (Finset.subset_univ _)
              (fun c _ hc => by rw [hpay_eq i c, if_neg hc])).symm
          rw [hrw]
          have hterm : ∀ c ∈ E.approves i ∩ W,
              (uniformBPI E W).pay i c = 1 / ((sat E W i : ℚ) + 1) := by
            intro c hc
            rw [hpay_eq i c, if_pos hc]
          rw [Finset.sum_congr rfl hterm]
          rw [Finset.sum_const, nsmul_eq_mul]
          rfl
        have hne : ((sat E W i : ℚ) + 1) ≠ 0 := by positivity
        have hrem : (uniformBPI E W).rem i = 1 / ((sat E W i : ℚ) + 1) := rfl
        rw [hrem, hsum]
        field_simp
        ring
      · intro c hcW
        apply Finset.sum_eq_zero
        intro i _
        rw [hpay_eq i c, if_neg]
        simp [hcW]
    · intro c hcW
      refine lt_of_eq_of_lt ?_ (hBPI c hcW)
      apply Finset.sum_congr rfl
      intro i _
      unfold bpiPot
      have hrem : (uniformBPI E W).rem i = 1 / ((sat E W i : ℚ) + 1) := rfl
      have hmp : maxPay (uniformBPI E W) W i ≤ 1 / ((sat E W i : ℚ) + 1) := by
        apply hmaxPay_le
        · positivity
        · intro c' _
          rw [hpay_eq i c']
          split_ifs with hif
          · exact le_refl _
          · positivity
      rw [hrem]
      exact max_eq_left hmp
