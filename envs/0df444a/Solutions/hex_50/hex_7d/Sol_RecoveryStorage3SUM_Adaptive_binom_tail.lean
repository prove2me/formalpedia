-- Prove2me | solution 1 for RecoveryStorage3SUM.Adaptive.binom_tail
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T04:06:34.616071+00:00
-- url     : https://prove2.me/submissions/ec52e73d-5d51-4087-875a-56c805d6afc1

import Mathlib
import Definitions.hex_f6.hex_e2.Def_RecoveryStorage3SUM_Adaptive_Protocol
import Definitions.hex_20.hex_f8.Def_RecoveryStorage3SUM_Adaptive_Laws

set_option autoImplicit false

namespace RS3_Q_binom
open RecoveryStorage3SUM.Adaptive

open Classical in
theorem main {α : Type*} (S : Finset α) (E : α → Prop) (J k : ℕ) :
    unifProb (Fintype.piFinset fun _ : Fin J => S)
        (fun x => k ≤ (Finset.univ.filter fun j => E (x j)).card) ≤
      (J.choose k : ℝ) * unifProb S E ^ k := by
  classical
  unfold unifProb
  suffices key : (((Fintype.piFinset fun _ : Fin J => S).filter
      (fun x => k ≤ (Finset.univ.filter fun j => E (x j)).card)).card : ℝ) /
      (Fintype.piFinset fun _ : Fin J => S).card ≤
      (J.choose k : ℝ) * (((S.filter E).card : ℝ) / S.card) ^ k by convert key
  set Ω := Fintype.piFinset fun _ : Fin J => S with hΩ
  set ev : (Fin J → α) → Prop := fun x => k ≤ (Finset.univ.filter fun j => E (x j)).card
  have hle1 : ((Ω.filter ev).card : ℝ) / (Ω.card : ℝ) ≤ 1 := by
    rcases Nat.eq_zero_or_pos Ω.card with h | h
    · simp [h]
    · rw [div_le_one (by exact_mod_cast h)]
      exact_mod_cast Finset.card_filter_le _ _
  rcases Nat.eq_zero_or_pos k with hk0 | hk0
  · subst hk0
    simp only [pow_zero, Nat.choose_zero_right, Nat.cast_one, mul_one]
    exact hle1
  by_cases hkJ : J < k
  · have : Ω.filter ev = ∅ := by
      apply Finset.filter_false_of_mem
      intro x _ h
      have h1 : (Finset.univ.filter fun j => E (x j)).card ≤ J := by
        calc _ ≤ (Finset.univ : Finset (Fin J)).card := Finset.card_filter_le _ _
          _ = J := by simp
      simp only [ev] at h
      omega
    rw [this]; simp only [Finset.card_empty, Nat.cast_zero, zero_div]
    positivity
  push Not at hkJ
  set s := S.card
  set fE := (S.filter E).card
  have hΩc : Ω.card = s ^ J := by rw [hΩ, Fintype.card_piFinset]; simp [s]
  rcases Nat.eq_zero_or_pos s with hs | hs
  · have : Ω.card = 0 := by rw [hΩc, hs]; exact zero_pow (by omega)
    rw [this]; simp only [Nat.cast_zero, div_zero]; positivity
  -- main case
  have hsub : Ω.filter ev ⊆ (Finset.powersetCard k (Finset.univ : Finset (Fin J))).biUnion
      (fun T => Fintype.piFinset fun j => if j ∈ T then S.filter E else S) := by
    intro x hx
    rw [Finset.mem_filter] at hx
    obtain ⟨T, hT, hTc⟩ := Finset.exists_subset_card_eq hx.2
    rw [Finset.mem_biUnion]
    refine ⟨T, Finset.mem_powersetCard.2 ⟨Finset.subset_univ _, hTc⟩, ?_⟩
    rw [Fintype.mem_piFinset]
    intro j
    have hxj : x j ∈ S := (Fintype.mem_piFinset.1 hx.1) j
    split_ifs with hj
    · have := hT hj
      rw [Finset.mem_filter] at this ⊢
      exact ⟨hxj, this.2⟩
    · exact hxj
  have hcardT : ∀ T ∈ Finset.powersetCard k (Finset.univ : Finset (Fin J)),
      (Fintype.piFinset fun j => if j ∈ T then S.filter E else S).card = fE ^ k * s ^ (J - k) := by
    intro T hT
    rw [Finset.mem_powersetCard] at hT
    rw [Fintype.card_piFinset]
    have : ∀ j, (if j ∈ T then S.filter E else S).card = if j ∈ T then fE else s := by
      intro j; split_ifs <;> rfl
    simp_rw [this]
    rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const]
    have h1 : (Finset.univ.filter fun j : Fin J => j ∈ T).card = k := by
      rw [Finset.filter_mem_eq_inter, Finset.univ_inter, hT.2]
    have h2 : (Finset.univ.filter fun j : Fin J => j ∉ T).card = J - k := by
      rw [Finset.filter_not, Finset.filter_mem_eq_inter, Finset.univ_inter,
        Finset.card_sdiff]
      simp [Finset.inter_univ, hT.2]
    rw [h1, h2]
  have hcard : (Ω.filter ev).card ≤ J.choose k * (fE ^ k * s ^ (J - k)) := by
    calc (Ω.filter ev).card ≤ _ := Finset.card_le_card hsub
      _ ≤ ∑ T ∈ Finset.powersetCard k (Finset.univ : Finset (Fin J)),
          (Fintype.piFinset fun j => if j ∈ T then S.filter E else S).card :=
          Finset.card_biUnion_le
      _ = ∑ T ∈ Finset.powersetCard k (Finset.univ : Finset (Fin J)), fE ^ k * s ^ (J - k) :=
          Finset.sum_congr rfl hcardT
      _ = J.choose k * (fE ^ k * s ^ (J - k)) := by
          rw [Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin,
            smul_eq_mul]
  have hsR : (0 : ℝ) < s := by exact_mod_cast hs
  rw [hΩc, Nat.cast_pow]
  have hJ : (s : ℝ) ^ J = (s : ℝ) ^ k * (s : ℝ) ^ (J - k) := by
    rw [← pow_add]; congr 1; omega
  rw [div_le_iff₀ (by positivity), hJ, div_pow]
  have hcR : ((Ω.filter ev).card : ℝ) ≤ (J.choose k : ℝ) * ((fE : ℝ) ^ k * (s : ℝ) ^ (J - k)) := by
    exact_mod_cast hcard
  calc ((Ω.filter ev).card : ℝ) ≤ (J.choose k : ℝ) * ((fE : ℝ) ^ k * (s : ℝ) ^ (J - k)) := hcR
    _ = (J.choose k : ℝ) * ((fE : ℝ) ^ k / (s : ℝ) ^ k) * ((s : ℝ) ^ k * (s : ℝ) ^ (J - k)) := by
        field_simp

end RS3_Q_binom

open RecoveryStorage3SUM.Adaptive in
open Classical in
theorem solution {α : Type*} (S : Finset α) (E : α → Prop) (J k : ℕ) :
    unifProb (Fintype.piFinset fun _ : Fin J => S)
        (fun x => k ≤ (Finset.univ.filter fun j => E (x j)).card) ≤
      (J.choose k : ℝ) * unifProb S E ^ k := by
  exact RS3_Q_binom.main S E J k
