-- Prove2me | solution 1 for PottsCIZeroFree.theorem_4_1
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @ANON CHIHAYA
-- created : 2026-12-08T08:51:14.946284+00:00
-- url     : https://prove2.me/submissions/330e8e8e-ebe5-4521-ab23-91f3d26d5229
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Theorems.hex_38.hex_16.Thm_PottsCIZeroFree_proposition_4_12
import Theorems.hex_35.hex_6f.Thm_PottsCIZeroFree_lemma_2_1

open Classical

namespace PottsCIZeroFree

/-- For `x > 0` every coloring has positive weight, so `Ẑ^τ_G(x) > 0` (`q ≥ 1`). -/
theorem sol41_normPinnedAt_pos {V : Type*} [Fintype V] (G : SimpleGraph V) (Λ : Set V) {q : ℕ}
    (hq : 0 < q) (τ : V → Fin q) {x : ℝ} (hx : 0 < x) : 0 < normPinnedAt G Λ τ x := by
  unfold normPinnedAt
  have : Nonempty ({v // v ∉ Λ} → Fin q) := ⟨fun _ => ⟨0, hq⟩⟩
  exact Finset.sum_pos (fun φ _ => pow_pos hx _) Finset.univ_nonempty

end PottsCIZeroFree

open PottsCIZeroFree in
theorem solution (q Δ : ℕ) (hq : 0 < q) (hΔ : 2 ≤ Δ) (hqΔ : 11 * Δ < 6 * q) :
    0 < (q : ℝ) / Δ - 11 / 6 ∧
    ∀ {V : Type*} [Fintype V] (G : SimpleGraph V), MaxDegLE G Δ →
      ∀ (Λ : Set V) (τ : V → Fin q), ∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ r, r ∉ Λ → ∀ a b : Fin q,
        0 < normPinnedAt G (childSet Λ r) (childPin τ r a) x ∧
        0 < normPinnedAt G (childSet Λ r) (childPin τ r b) x ∧
        childW1 G Λ τ r a b x ≤ 2 * (1 - x) * Δ / (q - 11 / 6 * (1 - x) * Δ) ∧
        2 * (1 - x) * Δ / (q - 11 / 6 * (1 - x) * Δ) ≤ 2 / ((q : ℝ) / Δ - 11 / 6) := by
  have hΔpos : (0 : ℝ) < Δ := by exact_mod_cast (show 0 < Δ by omega)
  have hqΔR : (11 : ℝ) * Δ < 6 * q := by exact_mod_cast hqΔ
  have hgap : 0 < (q : ℝ) / Δ - 11 / 6 := by
    rw [sub_pos, lt_div_iff₀ hΔpos]; linarith
  refine ⟨hgap, ?_⟩
  intro V _ G hG Λ τ x hx r hr a b
  -- `q ≥ Δ + 1` follows from `6q > 11Δ`
  have hqD : Δ + 1 ≤ q := by omega
  have hpos : ∀ c : Fin q, 0 < normPinnedAt G (childSet Λ r) (childPin τ r c) x := by
    intro c
    rcases eq_or_lt_of_le hx.1 with h0 | h0
    · rw [← h0]; exact (lemma_2_1 q Δ (by omega) hqD G hG _ _).2
    · exact sol41_normPinnedAt_pos G _ hq _ h0
  -- the denominator stays positive on `[0, 1]`
  have hden : 0 < (q : ℝ) - 11 / 6 * (1 - x) * Δ := by nlinarith [hx.1, hx.2]
  refine ⟨hpos a, hpos b, ?_, ?_⟩
  · rcases eq_or_lt_of_le hx.1 with h0 | h0
    · subst h0
      have h := (proposition_4_12 q Δ hq hΔ G hG Λ τ r hr a b).2 (by linarith)
      simpa using h
    · exact (proposition_4_12 q Δ hq hΔ G hG Λ τ r hr a b).1 x ⟨h0, hx.2⟩ (by nlinarith [hx.2])
  · have hrhs : 2 / ((q : ℝ) / Δ - 11 / 6) = 2 * Δ / (q - 11 / 6 * Δ) := by
      field_simp
    rw [hrhs, div_le_div_iff₀ hden (by linarith)]
    nlinarith [mul_nonneg (mul_nonneg hx.1 hΔpos.le) (Nat.cast_nonneg (α := ℝ) q)]
