-- Prove2me | solution 1 for PositivityTheory.KB.MomentRationality.Cz.Pk.ineqN
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T16:47:01.993519+00:00
-- url     : https://prove2.me/submissions/c34ed272-9724-4184-b931-aed22aa31ce4

import Definitions.hex_a2.hex_66.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_MomentEntryBounds_UnitaryConeEstimates_OmG
import Definitions.hex_44.hex_26.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_MomentEntryBounds_UnitaryConeEstimates_AbsLeA
import Theorems.hex_69.hex_ed.Thm_PositivityTheory_KB_MomentRationality_Cz_Pk_phi_ge
import Theorems.hex_a4.hex_96.Thm_PositivityTheory_KB_MomentRationality_Cz_Pk_w_le
import Theorems.hex_99.hex_21.Thm_PositivityTheory_KB_MomentRationality_Cz_Pk_abs_le_A

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory Finset
open scoped ENNReal
open PositivityTheory PositivityTheory.KB PositivityTheory.KB.MomentRationality PositivityTheory.KB.MomentRationality.Cz PositivityTheory.KB.MomentRationality.Cz.Pk
variable {ι : Type} {N : ℕ}
namespace PositivityTheory.KB.MomentRationality.Cz.Pk
theorem _root_.solution (n : ℕ) (hn : 1 ≤ n) (T B : ℝ) (hB : B < 2 * n) : ∃ c ε : ℝ, 0 < ε ∧ ∀ t : ℕ → ℝ,
    (∀ k, k + 1 ≤ n → t (k + 1) ≤ t k + T) → ∑ k ∈ range (n + 1), t k = 0 →
    B * ∑ k ∈ range n, |t k - t (k + 1)| - 2 * ∑ j ∈ range (n + 1), ∑ i ∈ range j, (t i - t j) ≤
      c - ε * ∑ k ∈ range (n + 1), |t k| := by
  set τ := max T 0 with hτdef
  have hτ : 0 ≤ τ := le_max_right _ _
  set Bp := max B 0 with hBpdef
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hBp : Bp < 2 * n := max_lt hB (by linarith)
  have hBp0 : 0 ≤ Bp := le_max_right _ _
  have hδ : 0 < 2 * (n : ℝ) - Bp := by linarith
  refine ⟨2 * n * Bp * τ + 2 * n ^ 3 * τ + (2 * n - Bp) * (2 * n * τ), (2 * n - Bp) / (n + 1),
    div_pos hδ (by positivity), ?_⟩
  intro t ht hs
  have h : ∀ k, k + 1 ≤ n → t (k + 1) ≤ t k + τ :=
    fun k hk => (ht k hk).trans (by linarith [le_max_left T 0])
  have hW := w_le t hτ n h
  have hΦ := phi_ge t hτ n h
  have hA : ∑ k ∈ range (n + 1), |t k| ≤ ((n : ℝ) + 1) * ((t 0 - t n) + 2 * n * τ) := by
    have h1 : ∑ k ∈ range (n + 1), |t k| ≤ ∑ k ∈ range (n + 1), ((t 0 - t n) + 2 * n * τ) :=
      sum_le_sum fun k hk => abs_le_A t hτ n h hs (by simp at hk; omega)
    rw [sum_const, card_range, nsmul_eq_mul] at h1
    push_cast at h1
    exact h1
  have hW0 : 0 ≤ ∑ k ∈ range n, |t k - t (k + 1)| := sum_nonneg fun _ _ => abs_nonneg _
  have hBW : B * ∑ k ∈ range n, |t k - t (k + 1)| ≤ Bp * ((t 0 - t n) + 2 * n * τ) :=
    (mul_le_mul_of_nonneg_right (le_max_left _ _) hW0).trans (mul_le_mul_of_nonneg_left hW hBp0)
  have hε : (2 * n - Bp) / (n + 1) * ∑ k ∈ range (n + 1), |t k| ≤
      (2 * n - Bp) * ((t 0 - t n) + 2 * n * τ) := by
    have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    rw [div_mul_eq_mul_div, div_le_iff₀ hpos]
    calc (2 * n - Bp) * ∑ k ∈ range (n + 1), |t k|
        ≤ (2 * n - Bp) * (((n : ℝ) + 1) * ((t 0 - t n) + 2 * n * τ)) :=
          mul_le_mul_of_nonneg_left hA hδ.le
      _ = (2 * n - Bp) * ((t 0 - t n) + 2 * n * τ) * (n + 1) := by ring
  nlinarith
end PositivityTheory.KB.MomentRationality.Cz.Pk
