-- Prove2me | solution 1 for SparseCCE.ThreePlayer.lemma_2_3
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-03T20:40:00.263603+00:00
-- url     : https://prove2.me/submissions/a9a6e189-6cb8-4d40-9145-ea281cf01128

import Mathlib
import Definitions.hex_f6.hex_b3.Def_SparseCCE_ThreePlayer_NormalForm

open SparseCCE.ThreePlayer

/-- The `(a, c)` entry of the pair marginal of a product law `⊗_j q_j` is `q_i a * q_k c`. -/
theorem sparseCCE_pair_prod {ι : Type*} [Fintype ι] [DecidableEq ι] {B : ι → Type*}
    [∀ j, Fintype (B j)] [∀ j, DecidableEq (B j)] (q : (j : ι) → B j → ℝ)
    (hq : ∀ j, IsDist (q j)) (i k : ι) (hik : i ≠ k) (a : B i) (c : B k) :
    (∑ b : (j : ι) → B j, if b i = a ∧ b k = c then ∏ j, q j (b j) else 0) = q i a * q k c := by
  classical
  let S : (j : ι) → Finset (B j) := fun j =>
    Finset.univ.filter (fun x => (∀ h : i = j, h ▸ a = x) ∧ (∀ h : k = j, h ▸ c = x))
  have hmem : ∀ b : (j : ι) → B j, b ∈ Fintype.piFinset S ↔ (b i = a ∧ b k = c) := by
    intro b
    simp only [Fintype.mem_piFinset, S, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro h
      exact ⟨((h i).1 rfl).symm, ((h k).2 rfl).symm⟩
    · rintro ⟨h1, h2⟩ j
      refine ⟨?_, ?_⟩
      · rintro rfl; exact h1.symm
      · rintro rfl; exact h2.symm
  have h1 : (∑ b : (j : ι) → B j, if b i = a ∧ b k = c then ∏ j, q j (b j) else 0)
      = ∑ b ∈ Fintype.piFinset S, ∏ j, q j (b j) := by
    rw [← Finset.sum_filter]
    congr 1
    ext b
    simp [hmem b]
  rw [h1, ← Finset.prod_univ_sum]
  have hg : ∀ j, (∑ x ∈ S j, q j x) =
      (if j = i then q i a else 1) * (if j = k then q k c else 1) := by
    intro j
    by_cases hji : j = i
    · subst hji
      have : S j = {a} := by
        ext x
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        constructor
        · intro h; exact (h.1 trivial).symm
        · rintro rfl; exact ⟨fun h => rfl, fun h => absurd h hik.symm⟩
      simp [this, hik]
    · by_cases hjk : j = k
      · subst hjk
        have : S j = {c} := by
          ext x
          simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
          constructor
          · intro h; exact (h.2 trivial).symm
          · rintro rfl; exact ⟨fun h => absurd h.symm hji, fun h => rfl⟩
        simp [this, hji]
      · have : S j = Finset.univ := by
          ext x
          simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
          exact ⟨fun h => absurd h.symm hji, fun h => absurd h.symm hjk⟩
        simp [this, hji, hjk, (hq j).2]
  simp only [hg, Finset.prod_mul_distrib, Finset.prod_ite_eq', Finset.mem_univ, if_true]

theorem solution {ι : Type*} [Fintype ι] [DecidableEq ι] {B : ι → Type*} [∀ j, Fintype (B j)]
    [∀ j, DecidableEq (B j)] (T : ℕ) (μ : ((j : ι) → B j) → ℝ) (hμ : IsTSparse T μ) :
    ∀ i k : ι, i ≠ k → (pairMarginal μ i k).rank ≤ T := by
  intro i k hik
  obtain ⟨w, p, _hw, hp, rfl⟩ := hμ
  let U : Matrix (B i) (Fin T) ℝ := fun a t => w t * p t i a
  let V : Matrix (Fin T) (B k) ℝ := fun t c => p t k c
  have hM : pairMarginal (mixture w p) i k = U * V := by
    ext a c
    simp only [pairMarginal, mixture, U, V]
    have : ∀ b : (j : ι) → B j, (if b i = a ∧ b k = c then ∑ t, w t * ∏ j, p t j (b j) else 0)
        = ∑ t, w t * (if b i = a ∧ b k = c then ∏ j, p t j (b j) else 0) := by
      intro b
      split_ifs <;> simp
    simp_rw [this]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [← Finset.mul_sum, sparseCCE_pair_prod (p t) (hp t) i k hik a c]
    ring
  rw [hM]
  calc (U * V).rank ≤ U.rank := Matrix.rank_mul_le_left U V
    _ ≤ Fintype.card (Fin T) := Matrix.rank_le_card_width U
    _ = T := Fintype.card_fin T
