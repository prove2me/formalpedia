-- Prove2me | solution 1 for MultAddExt.Multiplicative.lemma_4_38
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-03T16:20:39.322081+00:00
-- url     : https://prove2.me/submissions/a7c99d1c-8809-4478-8599-a4512c304633

import Mathlib


open Finset

theorem agree_le_of_ne {F : Type*} [Fintype F] [Field F] [DecidableEq F] (h : ℕ)
    (p p' : Polynomial F) (hp : p.natDegree ≤ h) (hp' : p'.natDegree ≤ h) (hne : p ≠ p') :
    (univ.filter (fun t => p.eval t = p'.eval t)).card ≤ h := by
  have hsub : p - p' ≠ 0 := sub_ne_zero.2 hne
  calc (univ.filter (fun t => p.eval t = p'.eval t)).card ≤ (p - p').roots.toFinset.card := by
        refine card_le_card fun t ht => ?_
        simp only [mem_filter, mem_univ, true_and] at ht
        simp [Multiset.mem_toFinset, Polynomial.mem_roots hsub, ht]
    _ ≤ (p - p').roots.card := Multiset.toFinset_card_le _
    _ ≤ (p - p').natDegree := Polynomial.card_roots' _
    _ ≤ h := (Polynomial.natDegree_sub_le _ _).trans (max_le hp hp')

theorem johnson_list {F : Type*} [Fintype F] [Field F] [DecidableEq F] (S : F → Finset F)
    (K h : ℕ) (hS : ∀ t, (S t).card ≤ K) (ξ : ℝ) (hξ : 0 < ξ)
    (hq : 2 * (h : ℝ) * K ≤ (Fintype.card F : ℝ) * ξ ^ 2) (A : Finset (Polynomial F))
    (hdeg : ∀ p ∈ A, p.natDegree ≤ h)
    (hag : ∀ p ∈ A, ξ * (Fintype.card F : ℝ) ≤
      ((univ.filter (fun t => p.eval t ∈ S t)).card : ℝ)) :
    (A.card : ℝ) ≤ 2 * K / ξ ^ 2 := by
  set q : ℝ := (Fintype.card F : ℝ) with hq_def
  set N : ℝ := (A.card : ℝ) with hN_def
  have hq0 : 0 < q := by simp only [q]; exact_mod_cast Fintype.card_pos
  set b : (Σ _ : F, F) → ℝ := fun x => ((A.filter (fun p => p.eval x.1 = x.2)).card : ℝ) with hb
  set T : Finset (Σ _ : F, F) := univ.sigma S with hT
  -- first moment
  have hsum1 : ∑ x ∈ T, b x = ∑ p ∈ A, ((univ.filter (fun t => p.eval t ∈ S t)).card : ℝ) := by
    simp only [b, card_eq_sum_ones, sum_filter]
    push_cast
    rw [sum_comm]
    refine sum_congr rfl fun p _ => ?_
    simp only [T, sum_sigma]
    refine sum_congr rfl fun t _ => ?_
    rw [sum_ite_eq]
  -- second moment
  have hsq_t : ∀ t : F, ∑ s, ((A.filter (fun p => p.eval t = s)).card : ℝ) ^ 2 =
      ∑ p ∈ A, ∑ p' ∈ A, if p.eval t = p'.eval t then (1 : ℝ) else 0 := by
    intro t
    simp only [card_eq_sum_ones, sum_filter, sq]
    push_cast
    simp_rw [sum_mul_sum, ite_zero_mul_ite_zero, one_mul]
    rw [sum_comm]; refine sum_congr rfl fun p _ => ?_
    rw [sum_comm]; refine sum_congr rfl fun p' _ => ?_
    by_cases hpp : p.eval t = p'.eval t
    · simp [hpp]
    · rw [if_neg hpp]; refine sum_eq_zero fun x _ => if_neg ?_; rintro ⟨h1, h2⟩; exact hpp (h1.trans h2.symm)
  have hpair : ∀ p ∈ A, ∑ p' ∈ A,
      ((univ.filter (fun t => p.eval t = p'.eval t)).card : ℝ) ≤ q + (N - 1) * h := by
    intro p hp
    rw [← Finset.add_sum_erase A _ hp]
    have hdiag : ((univ.filter (fun t => p.eval t = p.eval t)).card : ℝ) ≤ q := by
      simp only [q]; exact_mod_cast card_le_univ _
    have hoff : ∑ p' ∈ A.erase p,
        ((univ.filter (fun t => p.eval t = p'.eval t)).card : ℝ) ≤ ∑ p' ∈ A.erase p, (h : ℝ) := by
      refine sum_le_sum fun p' hp' => ?_
      exact_mod_cast agree_le_of_ne h p p' (hdeg p hp) (hdeg p' (mem_of_mem_erase hp'))
        (ne_of_mem_erase hp').symm
    rw [sum_const, card_erase_of_mem hp, nsmul_eq_mul,
      Nat.cast_sub (card_pos.2 ⟨p, hp⟩)] at hoff
    simp only [Nat.cast_one] at hoff
    linarith
  have hsum2 : ∑ x ∈ T, b x ^ 2 ≤ N * (q + (N - 1) * h) := by
    calc ∑ x ∈ T, b x ^ 2 = ∑ t, ∑ s ∈ S t, ((A.filter (fun p => p.eval t = s)).card : ℝ) ^ 2 := by
          simp only [T, b, sum_sigma]
      _ ≤ ∑ t, ∑ s, ((A.filter (fun p => p.eval t = s)).card : ℝ) ^ 2 := by
          refine sum_le_sum fun t _ => sum_le_sum_of_subset_of_nonneg (subset_univ _) ?_
          intros; positivity
      _ = ∑ p ∈ A, ∑ p' ∈ A, ((univ.filter (fun t => p.eval t = p'.eval t)).card : ℝ) := by
          simp_rw [hsq_t]
          simp only [card_eq_sum_ones, sum_filter]
          push_cast
          rw [sum_comm]; refine sum_congr rfl fun p _ => ?_
          rw [sum_comm]
      _ ≤ ∑ p ∈ A, (q + (N - 1) * h) := sum_le_sum hpair
      _ = N * (q + (N - 1) * h) := by rw [sum_const, nsmul_eq_mul]
  have hTcard : (T.card : ℝ) ≤ q * K := by
    have : T.card ≤ Fintype.card F * K := by
      simp only [T, card_sigma]
      calc ∑ t, (S t).card ≤ ∑ _t : F, K := sum_le_sum fun t _ => hS t
        _ = Fintype.card F * K := by rw [sum_const, card_univ, smul_eq_mul]
    simp only [q]; exact_mod_cast this
  have hCS : (∑ x ∈ T, b x) ^ 2 ≤ T.card * ∑ x ∈ T, b x ^ 2 := sq_sum_le_card_mul_sum_sq
  have hlow : N * (ξ * q) ≤ ∑ x ∈ T, b x := by
    rw [hsum1]
    calc N * (ξ * q) = ∑ _p ∈ A, ξ * q := by rw [sum_const, nsmul_eq_mul]
      _ ≤ _ := sum_le_sum hag
  have hN0 : 0 ≤ N := by positivity
  have hK0 : (0 : ℝ) ≤ K := by positivity
  have hs2 : 0 ≤ ∑ x ∈ T, b x ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
  have hmain : (N * (ξ * q)) ^ 2 ≤ q * K * (N * (q + (N - 1) * h)) := by
    calc (N * (ξ * q)) ^ 2 ≤ (∑ x ∈ T, b x) ^ 2 := pow_le_pow_left₀ (by positivity) hlow 2
      _ ≤ T.card * ∑ x ∈ T, b x ^ 2 := hCS
      _ ≤ q * K * (N * (q + (N - 1) * h)) :=
          mul_le_mul hTcard hsum2 hs2 (by positivity)
  rw [le_div_iff₀ (by positivity)]
  rcases hN0.eq_or_lt with h0 | hNpos
  · rw [← h0]; nlinarith
  have h1 : N * ξ ^ 2 * q ≤ K * (q + (N - 1) * h) := by
    have : N * q * (N * ξ ^ 2 * q) ≤ N * q * (K * (q + (N - 1) * h)) := by nlinarith
    exact le_of_mul_le_mul_left this (by positivity)
  have hh0 : (0 : ℝ) ≤ h := by positivity
  have h2 : N * ξ ^ 2 * q ≤ K * q + N * (q * ξ ^ 2) / 2 := by nlinarith
  have h3 : q * (N * ξ ^ 2) ≤ q * (2 * K) := by nlinarith
  exact le_of_mul_le_mul_left h3 hq0

theorem solution {F : Type*} [Fintype F] [Field F] [DecidableEq F] (S : F → Finset F)
    (K h : ℕ) (hS : ∀ t, (S t).card ≤ K) (ξ : ℝ) (hξ : 0 < ξ)
    (hq : 2 * (h : ℝ) * K ≤ (Fintype.card F : ℝ) * ξ ^ 2) :
    ({p : Polynomial F | p.natDegree ≤ h ∧
        ξ * (Fintype.card F : ℝ) ≤ ((Finset.univ.filter (fun t => p.eval t ∈ S t)).card : ℝ)}.ncard
      : ℝ) ≤ 2 * K / ξ ^ 2 := by
  set X := {p : Polynomial F | p.natDegree ≤ h ∧
        ξ * (Fintype.card F : ℝ) ≤ ((Finset.univ.filter (fun t => p.eval t ∈ S t)).card : ℝ)}
  by_cases hfin : X.Finite
  · rw [Set.ncard_eq_toFinset_card X hfin]
    refine johnson_list S K h hS ξ hξ hq hfin.toFinset (fun p hp => ?_) (fun p hp => ?_)
    · exact ((Set.Finite.mem_toFinset hfin).1 hp).1
    · exact ((Set.Finite.mem_toFinset hfin).1 hp).2
  · rw [Set.Infinite.ncard hfin]; simp only [Nat.cast_zero]; positivity
