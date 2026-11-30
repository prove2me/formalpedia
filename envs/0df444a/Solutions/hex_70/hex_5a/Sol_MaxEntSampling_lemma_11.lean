-- Prove2me | solution 1 for MaxEntSampling.lemma_11
-- status  : ACCEPTED   (prove)
-- author  : @OvermanOu
-- created : 2026-11-30T06:32:12.808735+00:00
-- url     : https://prove2.me/submissions/23b1871e-687d-4b1f-8cff-e02a2fc35e42

import Mathlib

open Finset

private lemma abel_sum_step (P f : ℕ → ℝ) (m : ℕ) (hm : 1 ≤ m) :
    ∑ k ∈ range m, (P (k + 1) - P k) * f k =
      P m * f (m - 1) - P 0 * f 0 + ∑ t ∈ Icc 1 (m - 1), P t * (f (t - 1) - f t) := by
  induction m, hm using Nat.le_induction with
  | base =>
    simp
    ring
  | succ m hm ih =>
    rw [Finset.sum_range_succ, ih]
    have hIcc : Icc 1 m = insert m (Icc 1 (m - 1)) := by
      ext t
      simp only [mem_insert, mem_Icc]
      omega
    have hnot : m ∉ Icc 1 (m - 1) := by
      simp only [mem_Icc]
      omega
    simp only [Nat.add_sub_cancel]
    rw [hIcc, Finset.sum_insert hnot]
    ring

private lemma abel_sum_parts {d : ℕ} (a b : Fin d → ℝ) (ha : ∑ i, a i = 0) :
    ∑ i, a i * b i =
      ∑ t ∈ Icc 1 (d - 1),
        (∑ i ∈ univ.filter (fun i : Fin d => i.val < t), a i) *
          ∑ i ∈ univ.filter (fun i : Fin d => i.val = t - 1), b i -
      ∑ t ∈ Icc 1 (d - 1),
        (∑ i ∈ univ.filter (fun i : Fin d => i.val < t), a i) *
          ∑ i ∈ univ.filter (fun i : Fin d => i.val = t), b i := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · simp
  let P : ℕ → ℝ := fun t => ∑ i ∈ univ.filter (fun i : Fin d => i.val < t), a i
  let f : ℕ → ℝ := fun k => ∑ i ∈ univ.filter (fun i : Fin d => i.val = k), b i
  have hP0 : P 0 = 0 := by simp [P]
  have hPd : P d = 0 := by
    have huniv : univ.filter (fun i : Fin d => i.val < d) = univ := by
      ext i
      simp
    dsimp [P]
    rw [huniv, ha]
  have hP_step : ∀ (k : ℕ) (hk : k < d), a ⟨k, hk⟩ = P (k + 1) - P k := by
    intro k hk_lt
    have hset : univ.filter (fun i : Fin d => i.val < k + 1) =
        insert ⟨k, hk_lt⟩ (univ.filter (fun i : Fin d => i.val < k)) := by
      ext i
      simp only [mem_filter, mem_univ, true_and, mem_insert, Fin.ext_iff]
      omega
    have hnot : (⟨k, hk_lt⟩ : Fin d) ∉ univ.filter (fun i : Fin d => i.val < k) := by
      simp
    dsimp [P]
    rw [hset, Finset.sum_insert hnot]
    ring
  have hf_val : ∀ (k : ℕ) (hk : k < d), f k = b ⟨k, hk⟩ := by
    intro k hk
    have hset : univ.filter (fun i : Fin d => i.val = k) = {⟨k, hk⟩} := by
      ext i
      simp [Fin.ext_iff]
    dsimp [f]
    rw [hset, Finset.sum_singleton]
  have hsum_range : ∑ i : Fin d, a i * b i = ∑ k ∈ range d, (P (k + 1) - P k) * f k := by
    refine Finset.sum_bij (fun i _ => i.val) (fun i _ => mem_range.mpr i.isLt)
      (fun _ _ _ _ h => Fin.ext h) (fun k hk => ⟨⟨k, mem_range.mp hk⟩, mem_univ _, rfl⟩)
      fun i _ => ?_
    have hi_lt : i.val < d := i.isLt
    rw [← hP_step i.val hi_lt, hf_val i.val hi_lt]
  rw [hsum_range, abel_sum_step P f d hd, hP0, hPd, zero_mul, zero_mul, sub_zero, zero_add]
  simp_rw [mul_sub, Finset.sum_sub_distrib]
  rfl

private lemma abel_sum_parts_simple {d : ℕ} (a b : Fin d → ℝ) (ha : ∑ i, a i = 0)
    (hmono : ∀ t ∈ Icc 1 (d - 1),
      0 ≤ (∑ i ∈ univ.filter (fun i : Fin d => i.val < t), a i) *
        (∑ i ∈ univ.filter (fun i : Fin d => i.val = t - 1), b i -
         ∑ i ∈ univ.filter (fun i : Fin d => i.val = t), b i)) :
    0 ≤ ∑ i, a i * b i := by
  rw [abel_sum_parts a b ha, ← Finset.sum_sub_distrib]
  refine Finset.sum_nonneg fun t ht => ?_
  have h := hmono t ht
  linarith

theorem solution {d : ℕ} (lam β : Fin d → ℝ) (hlam : Antitone lam) (hlam0 : ∀ i, 0 ≤ lam i)
    (hβ : Monotone β) (hβ0 : ∀ i, 0 ≤ β i) :
    (lam ∈ {θ : Fin d → ℝ | (∀ i, 0 ≤ θ i) ∧ Antitone θ ∧
        (∀ t : ℕ, 1 ≤ t → t ≤ d - 1 →
          ∑ i ∈ univ.filter (fun i : Fin d => i.val < t), θ i ≤
            ∑ i ∈ univ.filter (fun i : Fin d => i.val < t), lam i) ∧
        ∑ i, θ i = ∑ i, lam i} ∧
      ∀ θ ∈ {θ : Fin d → ℝ | (∀ i, 0 ≤ θ i) ∧ Antitone θ ∧
        (∀ t : ℕ, 1 ≤ t → t ≤ d - 1 →
          ∑ i ∈ univ.filter (fun i : Fin d => i.val < t), θ i ≤
            ∑ i ∈ univ.filter (fun i : Fin d => i.val < t), lam i) ∧
        ∑ i, θ i = ∑ i, lam i},
        ∑ i, lam i * β i ≤ ∑ i, θ i * β i) ∧
    (β ∈ {θ : Fin d → ℝ | (∀ i, 0 ≤ θ i) ∧ Monotone θ ∧
        (∀ t : ℕ, 1 ≤ t → t ≤ d - 1 →
          ∑ i ∈ univ.filter (fun i : Fin d => t ≤ i.val), θ i ≤
            ∑ i ∈ univ.filter (fun i : Fin d => t ≤ i.val), β i) ∧
        ∑ i, θ i = ∑ i, β i} ∧
      ∀ θ ∈ {θ : Fin d → ℝ | (∀ i, 0 ≤ θ i) ∧ Monotone θ ∧
        (∀ t : ℕ, 1 ≤ t → t ≤ d - 1 →
          ∑ i ∈ univ.filter (fun i : Fin d => t ≤ i.val), θ i ≤
            ∑ i ∈ univ.filter (fun i : Fin d => t ≤ i.val), β i) ∧
        ∑ i, θ i = ∑ i, β i},
        ∑ i, β i * lam i ≤ ∑ i, θ i * lam i) := by
  refine ⟨⟨⟨hlam0, hlam, fun _ _ _ => le_rfl, rfl⟩, ?_⟩,
    ⟨⟨hβ0, hβ, fun _ _ _ => le_rfl, rfl⟩, ?_⟩⟩
  · rintro θ ⟨_, _, hpref, htot⟩
    have ha : ∑ i, (θ i - lam i) = 0 := by
      rw [Finset.sum_sub_distrib, htot, sub_self]
    have hnonneg : 0 ≤ ∑ i, (θ i - lam i) * β i := by
      refine abel_sum_parts_simple (fun i => θ i - lam i) β ha fun t ht => ?_
      rcases mem_Icc.mp ht with ⟨ht1, htd⟩
      have htd' : t < d := by omega
      have hP_nonpos : ∑ i ∈ univ.filter (fun i : Fin d => i.val < t), (θ i - lam i) ≤ 0 := by
        rw [Finset.sum_sub_distrib, sub_nonpos]
        exact hpref t ht1 htd
      have hset1 : univ.filter (fun i : Fin d => i.val = t - 1) = {⟨t - 1, by omega⟩} := by
        ext i; simp [Fin.ext_iff]
      have hset2 : univ.filter (fun i : Fin d => i.val = t) = {⟨t, htd'⟩} := by
        ext i; simp [Fin.ext_iff]
      rw [hset1, hset2, Finset.sum_singleton, Finset.sum_singleton]
      have hβ_le : β ⟨t - 1, by omega⟩ ≤ β ⟨t, htd'⟩ := hβ (show (t - 1 : ℕ) ≤ t by omega)
      exact mul_nonneg_of_nonpos_of_nonpos hP_nonpos (sub_nonpos.mpr hβ_le)
    have hsplit : ∑ i, (θ i - lam i) * β i = ∑ i, θ i * β i - ∑ i, lam i * β i := by
      simp_rw [sub_mul, Finset.sum_sub_distrib]
    linarith
  · rintro θ ⟨_, _, hsuf, htot⟩
    have ha : ∑ i, (θ i - β i) = 0 := by
      rw [Finset.sum_sub_distrib, htot, sub_self]
    have hnonneg : 0 ≤ ∑ i, (θ i - β i) * lam i := by
      refine abel_sum_parts_simple (fun i => θ i - β i) lam ha fun t ht => ?_
      rcases mem_Icc.mp ht with ⟨ht1, htd⟩
      have htd' : t < d := by omega
      have hpart : ∀ g : Fin d → ℝ,
          ∑ i ∈ univ.filter (fun i : Fin d => i.val < t), g i +
            ∑ i ∈ univ.filter (fun i : Fin d => t ≤ i.val), g i = ∑ i, g i := by
        intro g
        have h1 := Finset.sum_filter_add_sum_filter_not (s := univ) (p := fun i : Fin d => i.val < t) g
        simpa [not_lt] using h1
      have hP_nonneg : 0 ≤ ∑ i ∈ univ.filter (fun i : Fin d => i.val < t), (θ i - β i) := by
        rw [Finset.sum_sub_distrib, sub_nonneg]
        have h1 := hpart θ
        have h2 := hpart β
        have h3 := hsuf t ht1 htd
        linarith
      have hset1 : univ.filter (fun i : Fin d => i.val = t - 1) = {⟨t - 1, by omega⟩} := by
        ext i; simp [Fin.ext_iff]
      have hset2 : univ.filter (fun i : Fin d => i.val = t) = {⟨t, htd'⟩} := by
        ext i; simp [Fin.ext_iff]
      rw [hset1, hset2, Finset.sum_singleton, Finset.sum_singleton]
      have hlam_ge : lam ⟨t, htd'⟩ ≤ lam ⟨t - 1, by omega⟩ := hlam (show (t - 1 : ℕ) ≤ t by omega)
      exact mul_nonneg hP_nonneg (sub_nonneg.mpr hlam_ge)
    have hsplit : ∑ i, (θ i - β i) * lam i = ∑ i, θ i * lam i - ∑ i, β i * lam i := by
      simp_rw [sub_mul, Finset.sum_sub_distrib]
    linarith
