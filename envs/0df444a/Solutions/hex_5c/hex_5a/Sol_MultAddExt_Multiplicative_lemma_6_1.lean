-- Prove2me | solution 1 for MultAddExt.Multiplicative.lemma_6_1
-- status  : ACCEPTED   (disprove)
-- author  : @axhoover
-- created : 2026-12-07T23:32:33.23468+00:00
-- url     : https://prove2.me/submissions/ff104375-9d3b-4222-b79d-d8f5570eb94b

import Mathlib
import Definitions.hex_ef.hex_a3.Def_MultAddExt_Multiplicative_FinDist

set_option autoImplicit false

open MultAddExt.Multiplicative in
theorem solution : ¬ (∀ (ε : ℝ) (hε : 0 < ε) (k n b ℓ : ℕ) (hkn : k ≤ n) (hn : ℓ * b = n)
    (X : (Fin n → Bool) → ℝ) (hX : IsDist X) (hk : (k : ℝ) ≤ minEntropy X),
    ∃ (Xs : Fin (ℓ + 1) → (Fin n → Bool) → ℝ) (lam : Fin (ℓ + 1) → ℝ),
      (∀ i, IsDist (Xs i)) ∧ (∀ i, 0 ≤ lam i) ∧ ∑ i, lam i = 1 ∧
      (∀ x, X x = ∑ i, lam i * Xs i x) ∧
      -- Property 1: the supports of the `X^(i)` with `λ_i > 0` partition `Supp(X)` …
      (∀ i j, i ≠ j → 0 < lam i → 0 < lam j → Disjoint (support (Xs i)) (support (Xs j))) ∧
      (∀ x, x ∈ support X ↔ ∃ i, 0 < lam i ∧ x ∈ support (Xs i)) ∧
      -- … and for `i ≥ 1`, membership of `x ∈ Supp(X)` in `Supp(X^(i))` depends on `x_[1,i]` only
      (∀ i : Fin (ℓ + 1), 1 ≤ i.val → ∀ x ∈ support X, ∀ y ∈ support X,
        prefixBits b i.val x = prefixBits b i.val y →
          (x ∈ support (Xs i) ↔ y ∈ support (Xs i))) ∧
      -- Property 2
      lam 0 ≤ ε ∧ (∀ i : Fin (ℓ + 1), 1 ≤ i.val → ε / (2 * n) ≤ lam i ∨ lam i = 0) ∧
      -- Property 3
      (∀ i : Fin (ℓ + 1), 1 ≤ i.val → 0 < lam i →
        (k : ℝ) / 2 - Real.logb 2 (2 * n / ε) ≤
          minEntropy (pushforward (prefixBits b i.val) (Xs i))) ∧
      -- Property 4
      (∀ i : Fin (ℓ + 1), 1 ≤ i.val → 0 < lam i →
        ∀ v ∈ support (pushforward (prefixBits b i.val) (Xs i)),
          (2 : ℝ) ^ (-(k : ℝ) / 2 - b - Real.logb 2 (2 * n / ε)) ≤
            pushforward (prefixBits b i.val) (Xs i) v) ∧
      -- Property 5
      (∀ i : Fin (ℓ + 1), 1 ≤ i.val → 0 < lam i →
        pushforward (prefixBits b i.val) (Xs i) =
          pushforward (prefixBits b i.val) (condDist X (support (Xs i))))) := by
  intro H
  have hX : IsDist (fun _ : Fin 0 → Bool => (1 : ℝ)) := by
    refine ⟨fun _ => zero_le_one, ?_⟩
    simp
  have hk : ((0 : ℕ) : ℝ) ≤ minEntropy (fun _ : Fin 0 → Bool => (1 : ℝ)) := by
    simp [minEntropy]
  obtain ⟨Xs, lam, -, -, hsum, -, -, -, -, h0, -⟩ :=
    H (1 / 2) (by norm_num) 0 0 0 0 le_rfl (by norm_num) _ hX hk
  have : lam 0 = 1 := by simpa using hsum
  rw [this] at h0
  norm_num at h0
