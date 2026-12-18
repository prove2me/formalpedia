-- Prove2me | solution 1 for BeyondLowerQuota.corollary_18_pav_slav_adams_uq_or_ejr
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T01:39:29.335523+00:00
-- url     : https://prove2.me/submissions/1cc0f98c-1fbc-48d3-b807-10b58c2a0be9

import Theorems.hex_c1.hex_2c.Thm_BeyondLowerQuota_theorem_17_uq_or_ejr_plus
import Theorems.hex_ed.hex_55.Thm_BeyondLowerQuota_observation_24_adams_av_simple_thiele
namespace BLQ_T17C
open BeyondLowerQuota
variable {V C : Type*} [Fintype V] [DecidableEq V] [Fintype C] [DecidableEq C]
lemma pav_ok : IsWeightFunction pavWeight ∧ (∀ i : ℕ, 1 ≤ i → 0 < pavWeight i) ∧
    ∃ α : ℝ, 0 < α ∧
      ((∀ i : ℕ, 1 ≤ i → (i : ℝ) - 1 < α / pavWeight i ∧ α / pavWeight i ≤ i) ∨
        (∀ i : ℕ, 1 ≤ i → (i : ℝ) - 1 ≤ α / pavWeight i ∧ α / pavWeight i < i)) := by
  refine ⟨⟨fun s hs => by unfold pavWeight; positivity, fun s hs => ?_⟩,
    fun i hi => ?_, 1, one_pos, Or.inl fun i hi => ?_⟩
  · unfold pavWeight
    have : (1 : ℝ) ≤ s := by exact_mod_cast hs
    apply one_div_le_one_div_of_le (by linarith); push_cast; linarith
  · unfold pavWeight
    have : (1 : ℝ) ≤ i := by exact_mod_cast hi
    positivity
  · unfold pavWeight
    have : (1 : ℝ) ≤ i := by exact_mod_cast hi
    rw [one_div_one_div]; constructor <;> linarith
lemma slav_ok : IsWeightFunction slavWeight ∧ (∀ i : ℕ, 1 ≤ i → 0 < slavWeight i) ∧
    ∃ α : ℝ, 0 < α ∧
      ((∀ i : ℕ, 1 ≤ i → (i : ℝ) - 1 < α / slavWeight i ∧ α / slavWeight i ≤ i) ∨
        (∀ i : ℕ, 1 ≤ i → (i : ℝ) - 1 ≤ α / slavWeight i ∧ α / slavWeight i < i)) := by
  refine ⟨⟨fun s hs => ?_, fun s hs => ?_⟩,
    fun i hi => ?_, 1/2, by norm_num, Or.inl fun i hi => ?_⟩
  · unfold slavWeight
    have : (1 : ℝ) ≤ s := by exact_mod_cast hs
    apply div_nonneg zero_le_one; linarith
  · unfold slavWeight
    have : (1 : ℝ) ≤ s := by exact_mod_cast hs
    apply one_div_le_one_div_of_le (by linarith); push_cast; linarith
  · unfold slavWeight
    have : (1 : ℝ) ≤ i := by exact_mod_cast hi
    apply div_pos one_pos; linarith
  · unfold slavWeight
    have : (1 : ℝ) ≤ i := by exact_mod_cast hi
    have hp : (0:ℝ) < 2 * i - 1 := by linarith
    rw [div_div_eq_mul_div, div_one]
    constructor <;> linarith
lemma obs_ok (n k : ℕ) (hnk : 2 ≤ n * k) :
    IsWeightFunction (obs24Weight n k) ∧ (∀ i : ℕ, 1 ≤ i → 0 < obs24Weight n k i) ∧
    ∃ α : ℝ, 0 < α ∧
      ((∀ i : ℕ, 1 ≤ i → (i : ℝ) - 1 < α / obs24Weight n k i ∧ α / obs24Weight n k i ≤ i) ∨
        (∀ i : ℕ, 1 ≤ i → (i : ℝ) - 1 ≤ α / obs24Weight n k i ∧ α / obs24Weight n k i < i)) := by
  have hnkR : (2 : ℝ) ≤ (n : ℝ) * k := by exact_mod_cast hnk
  refine ⟨⟨fun s hs => ?_, fun s hs => ?_⟩, fun i hi => ?_, 1, one_pos, Or.inr fun i hi => ?_⟩
  · unfold obs24Weight
    split_ifs with h
    · linarith
    · have : (2 : ℝ) ≤ s := by exact_mod_cast (show 2 ≤ s by omega)
      apply div_nonneg zero_le_one; linarith
  · unfold obs24Weight
    by_cases h : s ≤ 1
    · have hs1 : s = 1 := by omega
      subst hs1; norm_num; linarith
    · have h2 : ¬ (s + 1 ≤ 1) := by omega
      rw [if_neg h2, if_neg h]
      have : (2 : ℝ) ≤ s := by exact_mod_cast (show 2 ≤ s by omega)
      apply one_div_le_one_div_of_le (by linarith); push_cast; linarith
  · unfold obs24Weight
    split_ifs with h
    · linarith
    · have : (2 : ℝ) ≤ i := by exact_mod_cast (show 2 ≤ i by omega)
      apply div_pos one_pos; linarith
  · unfold obs24Weight
    split_ifs with h
    · have hi1 : i = 1 := by omega
      subst hi1
      simp only [le_refl, if_true, Nat.cast_one, sub_self]
      constructor
      · positivity
      · rw [div_lt_one (by linarith)]; linarith
    · have : (2 : ℝ) ≤ i := by exact_mod_cast (show 2 ≤ i by omega)
      rw [one_div_one_div]; constructor <;> linarith
theorem main (E : Election V C) (W : Finset C)
    (hW : W ∈ E.pav ∨ W ∈ E.slav ∨ W ∈ E.adamsAV) : E.UQ W ∨ E.EJRPlus W := by
  rcases hW with h | h | h
  · obtain ⟨h1, h2, h3⟩ := pav_ok
    exact theorem_17_uq_or_ejr_plus pavWeight h1 h2 h3 E W h
  · obtain ⟨h1, h2, h3⟩ := slav_ok
    exact theorem_17_uq_or_ejr_plus slavWeight h1 h2 h3 E W h
  · by_cases hnk : 2 ≤ Fintype.card V * E.k
    · obtain ⟨h1, h2, h3⟩ := obs_ok _ _ hnk
      rw [observation_24_adams_av_simple_thiele] at h
      exact theorem_17_uq_or_ejr_plus _ h1 h2 h3 E W h
    · 
      left
      have hk1 : E.k = 1 := by
        have := E.one_le_k
        obtain ⟨c⟩ : Nonempty C := by
          have := E.k_le_card
          exact Fintype.card_pos_iff.1 (by omega)
        obtain ⟨i, _⟩ := E.supported c
        have : 1 ≤ Fintype.card V := Fintype.card_pos_iff.2 ⟨i⟩
        have : Fintype.card V * E.k ≥ E.k := Nat.le_mul_of_pos_left _ (by omega)
        omega
      have hWk : W.card = E.k := (h 0 (by norm_num)).1
      intro c ⟨hcW, hc⟩
      obtain ⟨i, hi⟩ := E.supported c
      have his : i ∈ E.supporters c := by simp [Election.supporters, hi]
      have hlt := hc i his
      have hpos : 0 < E.candQuota c := by
        unfold Election.candQuota Election.quota
        have : 0 < (E.supporters c).card := Finset.card_pos.2 ⟨i, his⟩
        have : 0 < Fintype.card V := Fintype.card_pos_iff.2 ⟨i⟩
        have : 1 ≤ E.k := E.one_le_k
        positivity
      have hce : (1 : ℤ) ≤ ⌈E.candQuota c⌉ := Int.one_le_ceil_iff.2 hpos
      have hs : E.sat W i ≤ 1 := by
        unfold Election.sat; rw [← hk1, ← hWk]
        exact Finset.card_le_card Finset.inter_subset_right
      omega
end BLQ_T17C
open BeyondLowerQuota
theorem solution {V C : Type*} [Fintype V] [DecidableEq V] [Fintype C] [DecidableEq C]
    (E : Election V C) (W : Finset C)
    (hW : W ∈ E.pav ∨ W ∈ E.slav ∨ W ∈ E.adamsAV) : E.UQ W ∨ E.EJRPlus W :=
  BLQ_T17C.main E W hW
