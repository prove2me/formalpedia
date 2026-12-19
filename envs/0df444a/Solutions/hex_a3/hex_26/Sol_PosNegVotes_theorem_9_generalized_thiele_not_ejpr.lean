-- Prove2me | solution 1 for PosNegVotes.theorem_9_generalized_thiele_not_ejpr
-- status  : ACCEPTED   (prove)
-- author  : @N3thunt3r69
-- created : 2026-12-19T02:03:39.035141+00:00
-- url     : https://prove2.me/submissions/0febe6b4-64a6-45e9-b8b4-a239f3a9e795

import Mathlib
import Definitions.hex_c5.hex_fd.Def_PosNegVotes_GeneralizedThiele
import Definitions.hex_83.hex_35.Def_PosNegVotes_AsymmetricAxioms

set_option maxHeartbeats 900000
open PosNegVotes Finset

private lemma splitScore (f : ℕ → ℕ → ℝ)
    (R : (n m : ℕ) → Election (Fin n) (Fin m) → Finset (Fin m))
    (hR : ∀ n m E, Election.IsGenThieleOutcome E f (R n m E))
    (hej : ∀ n m E, Election.ProvidesEJPR E (R n m E))
    (a b J z d p k : ℕ) (hn : 0 < a + b) (hJ : J ≤ k) (hd : d ≤ J) (hp : p ≤ J) (hk : p + z ≤ k)
    (hfill : p = J ∨ p + z = k) (hall : p = J ∨ d = 0)
    (ha : (p : ℝ) * ↑(a + b) / k ≤ (a : ℝ) - (if d = 0 then 0 else (b : ℝ)))
    (hb : (z : ℝ) * ↑(a + b) / k ≤ b) :
    (a : ℝ) * f (J - d) 0 + b * f (if d = 0 then 0 else z) 0 ≤
      a * f p 0 + b * f z d := by
  let m := J + z + k
  obtain ⟨P, _, hP⟩ := exists_subset_card_eq (s := (univ : Finset (Fin m)))
    (n := J) (by simp [m]; omega)
  obtain ⟨Q, hQc, hQ⟩ := exists_subset_card_eq (s := Pᶜ) (n := z)
    (by rw [card_compl, hP, Fintype.card_fin]; unfold m; omega)
  have hPQ : Disjoint P Q := disjoint_left.mpr fun c hc hq => mem_compl.mp (hQc hq) hc
  obtain ⟨D, hDP, hD⟩ := exists_subset_card_eq (s := P) (n := d) (hP.symm ▸ hd)
  obtain ⟨U, _, hU⟩ := exists_subset_card_eq (s := (univ : Finset (Fin (a + b))))
    (n := a) (by simp)
  have hUc : Uᶜ.card = b := by rw [card_compl, Fintype.card_fin, hU]; omega
  let E : Election (Fin (a+b)) (Fin m) := {
    k := k, A := fun i => if i ∈ U then P else Q, D := fun i => if i ∈ U then ∅ else D
    disjoint_AD := by intro i; split; · simp
                      exact hPQ.symm.mono_right hDP
    k_le_card := by rw [Fintype.card_fin]; unfold m; omega
    voters_nonempty := by simpa using hn }
  let W := R _ _ E
  have score (X : Finset (Fin m)) : E.genThieleScore f X =
      a * f (X ∩ P).card 0 + b * f (X ∩ Q).card (X ∩ D).card := by
    unfold Election.genThieleScore
    rw [← sum_add_sum_compl U]
    have h₁ : (∑ i ∈ U, f (X ∩ E.A i).card (X ∩ E.D i).card) = ∑ _i ∈ U, f (X ∩ P).card 0 := by
      apply sum_congr rfl; intro i hi; simp [E, hi]
    have h₂ : (∑ i ∈ Uᶜ, f (X ∩ E.A i).card (X ∩ E.D i).card) =
        ∑ _i ∈ Uᶜ, f (X ∩ Q).card (X ∩ D).card := by
      apply sum_congr rfl; intro i hi; simp [E, mem_compl.mp hi]
    rw [h₁, h₂]; simp only [sum_const, hU, hUc, nsmul_eq_mul]
  have hwp : p ≤ (W ∩ P).card := by
    by_cases ph : p = 0
    · omega
    have hc : E.IsPositivelyCohesive U p := by
      refine ⟨P, by omega, ?_, ?_⟩
      · intro c hc; simp only [Election.commonApproved, mem_filter, mem_univ, true_and]
        intro i hi; simpa [E, hi] using hc
      intro c hc
      rw [Fintype.card_fin, hU]
      apply ha.trans
      apply sub_le_sub_left
      by_cases dh : d = 0
      · have he : D = ∅ := card_eq_zero.mp (hD.trans dh)
        simp [Election.disapprovers, E, he, dh]
      · rw [if_neg dh]
        have hs : E.disapprovers c ⊆ Uᶜ := by
          intro i hi
          apply mem_compl.mpr
          intro hu
          simpa [E, hu] using (mem_filter.mp hi).2
        exact_mod_cast (card_le_card hs).trans_eq hUc
    obtain ⟨i, hi, hi'⟩ := hej _ _ E p (by omega) (show p ≤ k by omega) U hc
    rw [inter_comm]; simpa only [show E.A i = P by simp [E, hi]] using hi'
  have hwq : z ≤ (W ∩ Q).card := by
    by_cases zh : z = 0
    · omega
    have hc : E.IsPositivelyCohesive Uᶜ z := by
      refine ⟨Q, by omega, ?_, ?_⟩
      · intro c hc; simp only [Election.commonApproved, mem_filter, mem_univ, true_and]
        intro i hi; simpa [E, mem_compl.mp hi] using hc
      intro c hc
      have hnD : c ∉ D := fun h => disjoint_left.mp hPQ (hDP h) hc
      have he : E.disapprovers c = ∅ := by
        ext i; by_cases hu : i ∈ U <;> simp [Election.disapprovers, E, hu, hnD]
      rw [Fintype.card_fin, hUc, he, card_empty, Nat.cast_zero, sub_zero]
      exact hb
    obtain ⟨i, hi, hi'⟩ := hej _ _ E z (by omega) (show z ≤ k by omega) Uᶜ hc
    rw [inter_comm]; simpa only [show E.A i = Q by simp [E, mem_compl.mp hi]] using hi'
  have hwQ : (W ∩ Q).card = z := le_antisymm ((card_le_card inter_subset_right).trans_eq hQ) hwq
  have hwP : (W ∩ P).card = p := by
    rcases hfill with hf | hf
    · exact le_antisymm ((card_le_card inter_subset_right).trans_eq (hP.trans hf.symm)) hwp
    have hh : (W ∩ P).card + (W ∩ Q).card ≤ k := by
      rw [← card_union_of_disjoint (hPQ.mono inter_subset_right inter_subset_right)]
      exact (card_le_card (union_subset inter_subset_left inter_subset_left)).trans (hR _ _ E).1
    omega
  have hwD : (W ∩ D).card = d := by
    rcases hall with h | h
    · have eq := eq_of_subset_of_card_le (show W ∩ P ⊆ P from inter_subset_right) (by omega)
      rw [inter_eq_right.mpr (hDP.trans (show P ⊆ W by rw [← eq]; exact inter_subset_left)), hD]
    · simp [card_eq_zero.mp (hD.trans h), h]
  let X := (P \ D) ∪ (if d = 0 then ∅ else Q)
  have hx : X.card ≤ k := by
    apply le_trans (card_union_le _ _)
    rw [card_sdiff_of_subset hDP]; split
    · rw [card_empty]; omega
    · omega
  have hxP : X ∩ P = P \ D := by
    ext c
    by_cases h : c ∈ P
    · have nq := disjoint_left.mp hPQ h
      by_cases dh : d = 0 <;> simp [X, dh, h, nq]
    · simp [h]
  have hxQ : (X ∩ Q).card = if d = 0 then 0 else z := by
    split
    · simp [X, *, disjoint_iff_inter_eq_empty.mp (hPQ.mono_left (sdiff_subset : P \ D ⊆ P))]
    · rw [inter_eq_right.mpr (show Q ⊆ X by simp [X, *]), hQ]
  have hxD : X ∩ D = ∅ := by
    ext c
    by_cases h : c ∈ D
    · have nq := disjoint_left.mp hPQ (hDP h)
      by_cases dh : d = 0 <;> simp [X, dh, h, nq]
    · simp [h]
  have hmax : E.genThieleScore f X ≤ E.genThieleScore f W := (hR _ _ E).2 X hx
  rw [score, score, hwP, hwQ, hwD, hxP, hxQ, hxD, card_empty, card_sdiff_of_subset hDP, hP, hD] at hmax
  exact hmax

theorem solution (f : ℕ → ℕ → ℝ) (hf : ∃ z s : ℕ, f z s < f z 0)
    (R : (n m : ℕ) → Election (Fin n) (Fin m) → Finset (Fin m))
    (hR : ∀ (n m : ℕ) (E : Election (Fin n) (Fin m)), E.IsGenThieleOutcome f (R n m E)) :
    ∃ (n m : ℕ) (E : Election (Fin n) (Fin m)), ¬ E.ProvidesEJPR (R n m E) := by
  by_contra! hej
  obtain ⟨z, s, hf⟩ := hf
  have hs : s ≠ 0 := fun h => by rw [h] at hf; exact lt_irrefl _ hf
  have hpos := sub_pos.mpr hf
  obtain ⟨t, ht⟩ := exists_nat_gt (2 * (s : ℝ) * (f s 0 - f 0 0) / (f z 0 - f z s))
  let J := t + s
  have hJ : 0 < J := by unfold J; omega
  have hJR : (0 : ℝ) < J := by exact_mod_cast hJ
  have h₁ := splitScore f R hR hej t s J s 0 t J hJ le_rfl (by omega) (by unfold J; omega)
    le_rfl (.inr rfl) (.inr rfl) (by rw [if_pos rfl]; change (t : ℝ) * ↑J / ↑J ≤ _; field_simp; simp)
    (by change (s : ℝ) * ↑J / ↑J ≤ _; field_simp; exact le_rfl)
  let k := 3 * (J + z)
  have hk : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by unfold k; omega)
  have h₂ := splitScore f R hR hej 2 1 J z s J k (by decide) (by unfold k; omega)
    (by unfold J; omega) le_rfl (by unfold k; omega) (.inl rfl) (.inl rfl)
    (by rw [if_neg hs, div_le_iff₀ hk]; unfold k; push_cast; linarith [Nat.cast_nonneg (α := ℝ) z])
    (by rw [div_le_iff₀ hk]; unfold k; push_cast; linarith)
  rw [Nat.sub_zero, if_pos rfl] at h₁
  rw [if_neg hs, show J - s = t by unfold J; omega] at h₂
  push_cast at h₂
  have h₃ := (div_lt_iff₀ hpos).mp ht
  linarith [mul_le_mul_of_nonneg_left h₂ (Nat.cast_nonneg (α := ℝ) t)]
