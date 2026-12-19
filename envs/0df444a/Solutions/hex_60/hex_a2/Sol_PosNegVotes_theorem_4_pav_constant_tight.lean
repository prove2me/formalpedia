-- Prove2me | solution 1 for PosNegVotes.theorem_4_pav_constant_tight
-- status  : ACCEPTED   (prove)
-- author  : @N3thunt3r69
-- created : 2026-12-19T02:22:53.951219+00:00
-- url     : https://prove2.me/submissions/69828650-44a0-4d42-b44c-7b0dc4df0768

import Mathlib
import Definitions.hex_50.hex_cb.Def_PosNegVotes_PAV

set_option maxHeartbeats 1000000
open PosNegVotes Finset

private lemma Hstep (m : ℕ) : (harmonic (m+1) : ℝ) = (harmonic m : ℝ) + 1 / ((m : ℝ)+1) := by
  rw [harmonic_succ]; push_cast; rw [one_div]

private lemma Hmono : Monotone (fun n => (harmonic n : ℝ)) := by
  apply monotone_nat_of_le_succ
  intro m
  rw [Hstep]; exact le_add_of_nonneg_right (by positivity)

private lemma Hgain (y t : ℕ) :
    (((y : ℝ)+1)*(y+2)) * ((harmonic (y+2*t) : ℝ) - harmonic y) ≤ (2*(y : ℝ)+3)*t := by
  induction t with
  | zero => simp
  | succ t ih =>
    have h₁ : 1 / (↑(y+2*t : ℕ) + (1 : ℝ)) ≤ 1 / ((y : ℝ)+1) := by
      apply one_div_le_one_div_of_le (by positivity); push_cast; linarith [Nat.cast_nonneg (α := ℝ) t]
    have h₂ : 1 / (↑(y+2*t+1 : ℕ) + (1 : ℝ)) ≤ 1 / ((y : ℝ)+2) := by
      apply one_div_le_one_div_of_le (by positivity); push_cast; linarith [Nat.cast_nonneg (α := ℝ) t]
    have he : ((y : ℝ)+1)*(y+2)*(1/((y : ℝ)+1) + 1/((y : ℝ)+2)) = 2*(y : ℝ)+3 := by
      field_simp; ring
    have hb := mul_le_mul_of_nonneg_left (add_le_add h₁ h₂)
      (show 0 ≤ ((y : ℝ)+1)*(y+2) by positivity)
    rw [show y + 2*t.succ = y + 2*t + 1 + 1 by omega, Hstep, Hstep, Nat.cast_succ t]
    linarith

private lemma Hloss (b k : ℕ) (hb : b ≤ k) :
    (k : ℝ) * ((harmonic k : ℝ) - harmonic b) ≥ ↑(k-b : ℕ) := by
  induction k, hb using Nat.le_induction with
  | base => simp
  | succ k h ih =>
    have he : ((k : ℝ)+1)*(1/((k : ℝ)+1)) = 1 := by field_simp
    have hm : (harmonic b : ℝ) ≤ harmonic k := Hmono h
    rw [Hstep, Nat.cast_succ, show k + 1 - b = (k-b) + 1 by omega, Nat.cast_add, Nat.cast_one]
    linarith

private lemma Hcompare (y k a b : ℕ) (h : a+b ≤ k) :
    (((y : ℝ)+1)*(y+2)) * (harmonic (a + (k + y - b)) : ℝ) +
        k * (2*(y : ℝ)+3) * (harmonic b : ℝ) ≤
      (((y : ℝ)+1)*(y+2)) * (harmonic y : ℝ) + k * (2*(y : ℝ)+3) * (harmonic k : ℝ) := by
  have hh : (harmonic (a + (k+y-b)) : ℝ) ≤ harmonic (y + 2*(k-b)) := Hmono (by omega)
  linarith only [mul_le_mul_of_nonneg_left hh (show 0 ≤ ((y : ℝ)+1)*(y+2) by positivity),
    Hgain y (k-b), mul_le_mul_of_nonneg_left (Hloss b k (by omega))
      (show 0 ≤ 2*(y : ℝ)+3 by positivity)]

theorem solution (η : ℝ) (hη : 0 < η) :
    ∃ (n m : ℕ) (E : Election (Fin n) (Fin m)) (S : Finset (Fin n)) (ℓ : ℝ) (W : Finset (Fin m)),
      S.Nonempty ∧ E.IsCohesive S ℓ ∧ E.IsPAVOutcome W ∧ E.avgsat S W < ℓ - 3 / 2 + η := by
  obtain ⟨y,hy⟩ := exists_nat_gt (1 / η)
  let u := (y+1)*(y+2)
  let k := 3*u+1
  let v := k*(2*y+3)
  let n := u+v
  let m := k+(k+y)
  have hu : 0 < u := by unfold u; positivity
  have hk : 0 < k := by unfold k; omega
  have hn : 0 < n := by unfold n; omega
  obtain ⟨S, _, hs⟩ := exists_subset_card_eq (s := (univ : Finset (Fin n))) (n := u)
    (by rw [card_univ, Fintype.card_fin]; unfold n; omega)
  have hsc : Sᶜ.card = v := by rw [card_compl, Fintype.card_fin, hs]; unfold n; omega
  have hs' : S.Nonempty := card_pos.mp (hs.symm ▸ hu)
  obtain ⟨A, _, ha⟩ := exists_subset_card_eq (s := (univ : Finset (Fin m))) (n := k)
    (by rw [card_univ, Fintype.card_fin]; unfold m; omega)
  let B := Aᶜ
  have hb : B.card = k+y := by unfold B; rw [card_compl, Fintype.card_fin, ha]; unfold m; omega
  have hab : Disjoint A B := disjoint_compl_right
  obtain ⟨W,hw,hwk⟩ := exists_subset_card_eq (s := B) (n := k) (by omega)
  let E : Election (Fin n) (Fin m) := {
    k := k, A := fun i => if i ∈ S then A else B, D := fun i => if i ∈ S then B else ∅
    disjoint_AD := by intro i; split; · exact hab
                      simp
    k_le_card := by rw [Fintype.card_fin]; unfold m; omega
    voters_nonempty := by simpa using hn }
  have util (i : Fin n) (X : Finset (Fin m)) : E.utility i X =
      (E.A i ∩ X).card + (E.D i \ X).card := by
    have he : E.ballotItems i ∩ completeOutcome X = (E.A i ∩ X).disjSum (E.D i \ X) := by
      ext z; cases z <;> simp [Election.ballotItems, completeOutcome]
    rw [Election.utility, he, card_disjSum]
  have utilS (i : Fin n) (hi : i ∈ S) (X : Finset (Fin m)) : E.utility i X =
      (A ∩ X).card + (k+y - (B ∩ X).card) := by
    rw [util, show E.A i = A by simp [E,hi], show E.D i = B by simp [E,hi]]
    have := card_sdiff_add_card_inter B X
    omega
  have utilO (i : Fin n) (hi : i ∈ Sᶜ) (X : Finset (Fin m)) : E.utility i X = (B ∩ X).card := by
    rw [util]; simp [E,mem_compl.mp hi]
  have haw : A ∩ W = ∅ := disjoint_iff_inter_eq_empty.mp (hab.mono_right hw)
  have hbw : B ∩ W = W := inter_eq_right.mpr hw
  have score (X : Finset (Fin m)) : E.pavScore X =
      u * (harmonic ((A ∩ X).card + (k+y - (B ∩ X).card)) : ℝ) + v * (harmonic (B ∩ X).card : ℝ) := by
    unfold Election.pavScore
    rw [← sum_add_sum_compl S]
    have h₁ : (∑ i ∈ S, (harmonic (E.utility i X) : ℝ)) =
        ∑ _i ∈ S, (harmonic ((A ∩ X).card + (k+y - (B ∩ X).card)) : ℝ) := by
      apply sum_congr rfl; intro i hi; rw [utilS i hi]
    have h₂ : (∑ i ∈ Sᶜ, (harmonic (E.utility i X) : ℝ)) =
        ∑ _i ∈ Sᶜ, (harmonic (B ∩ X).card : ℝ) := by
      apply sum_congr rfl; intro i hi; rw [utilO i hi]
    rw [h₁,h₂]; simp only [sum_const,hs,hsc,nsmul_eq_mul]
  let ℓ := (u : ℝ) / n * ((k+y : ℕ) + (k : ℝ))
  refine ⟨n, m, E, S, ℓ, W, hs', ?_, ?_, ?_⟩
  · have hA : A ⊆ E.commonApproved S := by
      intro c hc; simp only [Election.commonApproved, mem_filter, mem_univ, true_and]
      intro i hi; simpa [E,hi] using hc
    have hB : B ⊆ E.commonDisapproved S := by
      intro c hc; simp only [Election.commonDisapproved, mem_filter, mem_univ, true_and]
      intro i hi; simpa [E,hi] using hc
    unfold Election.IsCohesive
    rw [Fintype.card_fin, hs, min_eq_left (show E.k ≤ (E.commonApproved S).card from ha.ge.trans (card_le_card hA))]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact add_le_add (by exact_mod_cast (hb ▸ card_le_card hB : k+y ≤ (E.commonDisapproved S).card)) le_rfl
  · refine ⟨hwk.le, ?_⟩
    intro X hx
    have hx' : (A ∩ X).card + (B ∩ X).card ≤ k := by
      rw [← card_union_of_disjoint (hab.mono inter_subset_left inter_subset_left)]
      exact (card_le_card (union_subset inter_subset_right inter_subset_right)).trans hx
    rw [score X, score W, haw, hbw, hwk, card_empty, zero_add, Nat.add_sub_cancel_left]
    unfold u v; push_cast
    exact Hcompare y k _ _ hx'
  · have hu' : (0 : ℝ) < u := by exact_mod_cast hu
    have hsat : E.avgsat S W = (y : ℝ) := by
      have he : (∑ i ∈ S, (E.utility i W : ℝ)) = ∑ _i ∈ S, (y : ℝ) := by
        apply sum_congr rfl; intro i hi; rw [utilS i hi, haw, hbw, hwk]; simp
      rw [Election.avgsat, he, sum_const, hs, nsmul_eq_mul]; field_simp
    rw [hsat]
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    have hη' : 1 < (y : ℝ) * η := (div_lt_iff₀ hη).mp hy
    have hratio : (3 : ℝ) * u < k := by exact_mod_cast (show 3*u < k by unfold k; omega)
    have hk' : (0 : ℝ) < k := by exact_mod_cast hk
    have hgap : (3 : ℝ) * u + k < 2 * η * n := by
      have hv' : (v : ℝ) = k * (2 * (y : ℝ) + 3) := by unfold v; push_cast; rfl
      unfold n; rw [Nat.cast_add u v,hv']
      nlinarith [mul_lt_mul_of_pos_right hη' hk', mul_pos hη hk', mul_pos hη hu']
    have he : ℓ * n - (y : ℝ) * n = (3 * (y : ℝ)+4) * k := by
      unfold ℓ
      rw [div_mul_eq_mul_div, div_mul_cancel₀ _ hn'.ne']
      unfold n v u; push_cast; ring
    have hn'' : (n : ℝ) = u + (k : ℝ) * (2*y+3) := by unfold n v; push_cast; rfl
    apply lt_of_mul_lt_mul_right _ hn'.le
    linarith only [hgap,he,hn'']
