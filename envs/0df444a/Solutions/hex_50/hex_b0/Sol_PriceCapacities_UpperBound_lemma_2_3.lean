-- Prove2me | solution 1 for PriceCapacities.UpperBound.lemma_2_3
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @sudarshan.shy
-- created : 2026-11-27T22:32:39.85111+00:00
-- url     : https://prove2.me/submissions/634dba81-b6dd-4a37-9a94-3c7a9eb5b64c
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Definitions.hex_68.hex_75.Def_PriceCapacities_UpperBound_Foundations
import Theorems.hex_0f.hex_11.Thm_DetTerminalEmbedding1373_Real_deterministic_terminal_embedding
open CapCoreset

private theorem upperBound_of_terminal_dimension
    (h : ∀ (n d : ℕ), 0 < n → 2 ≤ n →
      ∀ (x : Fin n → Euc d), Function.Injective x →
      ∀ δ : ℝ, 0 < δ → δ ≤ 1 / 2 →
      ∀ s : ℕ, 2 ≤ s → (s : ℝ) ≤ 1 / (δ / 6)^2 →
      ∃ m : ℕ, (m : ℝ) ≤ 2 + 4644864 / (δ^4 * (s : ℝ)) * Real.log (n : ℝ) ∧
        ∃ f : Euc d → Euc m, ∀ i y,
          (1 - δ) * ‖y - x i‖ ≤ ‖f y - f (x i)‖ ∧
          ‖f y - f (x i)‖ ≤ (1 + δ) * ‖y - x i‖) : TerminalEmbeddingLemma := by
  classical
  refine ⟨80000000, by norm_num, ?_⟩
  intro d T hn α ha ha'
  let δ := α / 4
  have hd : 0 < δ := by dsimp [δ]; positivity
  have hd1 : δ < 1 / 2 := by dsimp [δ]; linarith
  have hds : δ^2 < 1 := by nlinarith [mul_pos hd (show 0 < 1 - δ by linarith)]
  let s := ⌈1 / δ^2⌉₊ + 2
  have hs : 2 ≤ s := by dsimp [s]; omega
  have hsreal : (s : ℝ) = (⌈1 / δ^2⌉₊ : ℝ) + 2 := by dsimp [s]; push_cast <;> rfl
  have hsupper : (s : ℝ) ≤ 1 / (δ / 6)^2 := by
    rw [hsreal]
    have hc := Nat.ceil_lt_add_one (by positivity : 0 ≤ 1 / δ^2)
    calc (⌈1 / δ^2⌉₊ : ℝ) + 2 ≤ 1 / δ^2 + 3 := by linarith
      _ ≤ 1 / (δ / 6)^2 := by
        rw [show 1 / (δ / 6)^2 = 36 / δ^2 by ring]
        calc 1 / δ^2 + 3 = (1 + 3 * δ^2) / δ^2 := by field_simp
          _ ≤ 36 / δ^2 := div_le_div_of_nonneg_right (by linarith) (sq_nonneg _)
  have hsl : 1 / δ^2 ≤ (s : ℝ) := by rw [hsreal]; linarith [Nat.le_ceil (1 / δ^2)]
  let e := T.equivFin
  let x (i : Fin T.card) : Euc d := (e.symm i).val
  have hi : Function.Injective x := Subtype.val_injective.comp e.symm.injective
  obtain ⟨m, hdim, f, hf⟩ := h T.card d (by omega) hn x hi δ hd hd1.le s hs hsupper
  have hnR : (2 : ℝ) ≤ T.card := by exact_mod_cast hn
  have hlog : (1 / 2 : ℝ) ≤ Real.log T.card := by
    have h2 := Real.log_le_log (by norm_num : (0:ℝ)<2) hnR
    linarith [Real.log_two_gt_d9]
  have hinv : (1 : ℝ) ≤ α⁻¹ := (one_le_inv₀ ha).2 (by linarith)
  have ha2 : (1 : ℝ) ≤ α⁻¹ ^ 2 := by nlinarith [sq_nonneg (α⁻¹ - 1)]
  have hlarge : 1 / 2 ≤ α⁻¹^2 * Real.log T.card :=
    le_trans hlog (le_mul_of_one_le_left (by linarith) ha2)
  have hden : δ^2 ≤ δ^4 * s := by
    calc δ^2 = δ^4 * (1 / δ^2) := by field_simp
      _ ≤ δ^4 * s := mul_le_mul_of_nonneg_left hsl (by positivity)
  have hfactor : 4644864 / (δ^4 * (s : ℝ)) ≤ 4644864 * 16 * α⁻¹^2 := by
    calc 4644864 / (δ^4 * (s : ℝ)) ≤ 4644864 / δ^2 :=
          div_le_div_of_nonneg_left (by norm_num) (by positivity) hden
      _ = 4644864 * 16 * α⁻¹^2 := by dsimp [δ]; field_simp <;> ring
  refine ⟨m, ?_, fun y => (1 - δ)⁻¹ • f y, ?_⟩
  · have hc := mul_le_mul_of_nonneg_right hfactor (show 0 ≤ Real.log T.card by linarith)
    nlinarith only [hdim,hc,hlarge]
  · intro a hat y
    have hh := hf (e ⟨a,hat⟩) y
    have hxa : x (e ⟨a,hat⟩) = a := by simp [x]
    rw [hxa, norm_sub_rev y a, norm_sub_rev (f y) (f a)] at hh
    have hp : 0 < 1 - δ := by linarith
    rw [← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hp)]
    constructor
    · exact (le_inv_mul_iff₀ hp).2 hh.1
    · apply (inv_mul_le_iff₀ hp).2
      calc ‖f a - f y‖ ≤ (1 + δ) * ‖a - y‖ := hh.2
        _ ≤ (1 - δ) * ((1 + α) * ‖a - y‖) := by
          rw [← mul_assoc]
          apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
          dsimp [δ]
          nlinarith [mul_nonneg ha.le (show 0 ≤ 2 - α by linarith)]
theorem solution : CapCoreset.TerminalEmbeddingLemma := by
  apply upperBound_of_terminal_dimension
  intro n d hn hn2 x hx δ hδ hδ' s hs hs'
  obtain ⟨_, _, _, _, _, _, _, _, H⟩ := DetTerminalEmbedding1373.Real.deterministic_terminal_embedding
  have hh := H n d hn x hx δ hδ hδ' s hs hs'
  exact ⟨_, (hh.2.2.2.2.2.1 hn2).2.2.1, _, hh.2.2.2.1⟩
