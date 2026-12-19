-- Prove2me | solution 1 for MixedPB.rebalanced_invariant_of_raising_high_payments
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T17:50:23.182927+00:00
-- url     : https://prove2.me/submissions/2ff19b9a-0ee3-4c5f-8d33-c3efe516cdd7

import Theorems.hex_4f.hex_e5.Thm_MixedPB_rebalanced_endowment_eq_min

set_option autoImplicit false

open MixedPB in
theorem solution {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P]
    (I : Instance n P) (α : ℝ) (π π' b : Fin n → ℝ) (L : ℝ)
    (hb : IsRebalanced I α π b) (hL : IsMinimumEndowment π b L)
    (hlow : ∀ i, π i < L → π' i = π i) (hhigh : ∀ i, L ≤ π i → L ≤ π' i) :
    IsRebalanced I α π' b := by
  obtain ⟨⟨hb0, hsum⟩, -, -, -⟩ := id hb
  have F1 : ∀ i, π i < L → π i + b i = L := fun i hi =>
    rebalanced_endowment_eq_min I α π b L hb hL i (by linarith [hL.1 i])
  have F2 : ∀ i, L ≤ π i → b i = 0 := by
    intro i hi
    by_contra hne
    have hpos : 0 < b i := lt_of_le_of_ne (hb0 i) (Ne.symm hne)
    have := rebalanced_endowment_eq_min I α π b L hb hL i hpos
    linarith
  refine ⟨⟨hb0, hsum⟩, ?_⟩
  by_cases hS : ∃ i, π i < L
  · obtain ⟨i0, hi0⟩ := hS
    have hE : IsMinimumEndowment π' b L := by
      refine ⟨fun i => ?_, i0, by rw [hlow i0 hi0]; exact F1 i0 hi0⟩
      by_cases hi : π i < L
      · rw [hlow i hi]; exact (F1 i hi).ge
      · push Not at hi; linarith [hhigh i hi, hb0 i]
    refine ⟨L, hE, ?_⟩
    rintro b'' L'' ⟨hb0'', hsum''⟩ ⟨hL'', -⟩
    set S := Finset.univ.filter fun i => π i < L with hSdef
    have hSne : S.Nonempty := ⟨i0, by simp [hSdef, hi0]⟩
    have h1 : ∑ i ∈ S, L'' ≤ ∑ i ∈ S, (π i + b'' i) := by
      refine Finset.sum_le_sum fun i hi => ?_
      have hi' : π i < L := (Finset.mem_filter.1 hi).2
      have := hL'' i; rw [hlow i hi'] at this; exact this
    have h2 : ∑ i ∈ S, b'' i ≤ ∑ i, b'' i :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun i _ _ => hb0'' i
    have h3 : ∑ i ∈ S, b i = ∑ i, b i := by
      refine Finset.sum_subset (Finset.subset_univ _) fun i _ hi => ?_
      have : ¬ π i < L := fun h => hi (by simp [hSdef, h])
      exact F2 i (not_lt.1 this)
    have h4 : ∑ i ∈ S, (π i + b i) = ∑ i ∈ S, L :=
      Finset.sum_congr rfl fun i hi => F1 i (Finset.mem_filter.1 hi).2
    rw [Finset.sum_add_distrib] at h1 h4
    simp only [Finset.sum_const, nsmul_eq_mul] at h1 h4
    have hcard : (0 : ℝ) < S.card := by exact_mod_cast hSne.card_pos
    have : (S.card : ℝ) * L'' ≤ S.card * L := by linarith
    exact le_of_mul_le_mul_left this hcard
  · push Not at hS
    have hb00 : ∀ i, b i = 0 := fun i => F2 i (hS i)
    have : Nonempty (Fin n) := ⟨⟨0, I.n_pos⟩⟩
    obtain ⟨j, -, hj⟩ := Finset.exists_min_image Finset.univ (fun i => π' i + b i)
      Finset.univ_nonempty
    refine ⟨π' j + b j, ⟨fun i => hj i (Finset.mem_univ _), j, rfl⟩, ?_⟩
    rintro b'' L'' ⟨hb0'', hsum''⟩ ⟨hL'', -⟩
    have hzero : ∑ i, b'' i = 0 := by
      rw [hsum'', ← hsum]; exact Finset.sum_eq_zero fun i _ => hb00 i
    have hb''0 := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => hb0'' i).1 hzero j
      (Finset.mem_univ _)
    have := hL'' j
    rw [hb''0] at this
    rw [hb00 j]; linarith
