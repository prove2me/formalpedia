-- Prove2me | solution 1 for PottsCIZeroFree.corollary_4_13
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @ANON CHIHAYA
-- created : 2026-12-08T08:55:43.105102+00:00
-- url     : https://prove2.me/submissions/99d16031-976b-462c-a755-09dc1fd406fd
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Theorems.hex_38.hex_16.Thm_PottsCIZeroFree_proposition_4_12
import Theorems.hex_1e.hex_02.Thm_PottsCIZeroFree_critical_hard_coupling_independence

open Classical

namespace PottsCIZeroFree

/-- For `x > 0` every coloring has positive weight, so `Ẑ^τ_G(x) > 0` (`q ≥ 1`). -/
theorem sol413_normPinnedAt_pos {V : Type*} [Fintype V] (G : SimpleGraph V) (Λ : Set V)
    {q : ℕ} (hq : 0 < q) (τ : V → Fin q) {x : ℝ} (hx : 0 < x) : 0 < normPinnedAt G Λ τ x := by
  unfold normPinnedAt
  have : Nonempty ({v // v ∉ Λ} → Fin q) := ⟨fun _ => ⟨0, hq⟩⟩
  exact Finset.sum_pos (fun φ _ => pow_pos hx _) Finset.univ_nonempty

end PottsCIZeroFree

open PottsCIZeroFree in
theorem solution (q Δ : ℕ) (hΔ : 2 ≤ Δ) (hq : 6 * q = 11 * Δ) :
    (∃ C₀ : ℝ, 0 ≤ C₀ ∧ CouplingIndependent q (GDelta Δ) C₀ {0}) ∧
      ∀ δ ∈ Set.Ioc (0 : ℝ) 1,
        CouplingIndependent q (GDelta Δ) (12 / (11 * δ)) (Set.Icc δ 1) := by
  refine ⟨critical_hard_coupling_independence q Δ hΔ hq, ?_⟩
  intro δ hδ n G hG Λ τ r hr a b x hx
  have hq0 : 0 < q := by omega
  have hx0 : 0 < x := lt_of_lt_of_le hδ.1 hx.1
  have hΔpos : (0 : ℝ) < Δ := by exact_mod_cast (show 0 < Δ by omega)
  have hqR : (6 : ℝ) * q = 11 * Δ := by exact_mod_cast hq
  refine ⟨sol413_normPinnedAt_pos G _ hq0 _ hx0, sol413_normPinnedAt_pos G _ hq0 _ hx0, ?_⟩
  -- Proposition 4.12 at `x ∈ (0, 1]`; with `q = 11Δ/6` the threshold reads `(1 - x) q < q`
  have hthr : (11 / 6 : ℝ) * (1 - x) * Δ < q := by nlinarith
  have h := (proposition_4_12 q Δ hq0 hΔ G hG Λ τ r hr a b).1 x ⟨hx0, hx.2⟩ hthr
  refine le_trans h ?_
  -- `2(1 - x)Δ / (q - (11/6)(1 - x)Δ) = 12(1 - x)/(11x) ≤ 12/(11δ)`
  have hden : 0 < (q : ℝ) - 11 / 6 * (1 - x) * Δ := by linarith
  rw [div_le_div_iff₀ hden (by nlinarith [hδ.1])]
  nlinarith [mul_pos hΔpos hδ.1, mul_nonneg hΔpos.le (sub_nonneg.mpr hx.2),
    mul_nonneg (mul_nonneg hΔpos.le hδ.1.le) (sub_nonneg.mpr hx.2),
    mul_nonneg (mul_nonneg hΔpos.le (sub_nonneg.mpr hx.1)) (sub_nonneg.mpr hx.2)]
