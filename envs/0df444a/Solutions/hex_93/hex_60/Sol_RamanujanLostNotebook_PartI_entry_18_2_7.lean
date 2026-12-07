-- Prove2me | solution 1 for RamanujanLostNotebook.PartI.entry_18_2_7
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-06T17:11:19.355839+00:00
-- url     : https://prove2.me/submissions/69caddbf-07d9-4eff-a553-e85385bddd4e

import Definitions.hex_24.hex_2d.Def_RamanujanLostNotebook_PartI_shared_thetaPsi
import Definitions.hex_02.hex_44.Def_RNotes_PartI_Chapter18_Entry_18_2_7
import Mathlib

/-!
# Prove2Me node `RamanujanLostNotebook.PartI.entry_18_2_7`

Title: Eight-triangle Lambert series.
Source: G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 18, Entry 18.2.7, p. 401, eq. (3.24).
Follows from: `RNotes.PartI.Chapter18.Entry_18_2_7.entry_18_2_7`. Theorem entry_18_2_7 (q : ℂ) proves the statement def `RNotes.PartI.Chapter18.entry07` of Statements.lean, which is the same identity for every complex q with ‖q‖ < 1 (statements compared; the module has no sorry). Confidence: high.
Difference: extra conjuncts. The node also asserts Summable s1 and that every denominator 1 - q ^ (2(n+1)) is nonzero; rnote's statement asserts only the identity, written with tsum. rnote has only private summability helpers in the module, so these conjuncts must be proved separately (denominators: ‖q ^ k‖ < 1 for k ≥ 1).
Difference: none in the domain (rnote's printedDomain q is ‖q‖ < 1).
Difference: none for psi (thetaPsi and rnote's psi have the same defining series ∑' n : ℕ, q ^ (n * (n + 1) / 2)).
-/
namespace RamanujanLostNotebook.PartI
end RamanujanLostNotebook.PartI

open RamanujanLostNotebook.PartI
theorem solution (q : ℂ) (hq : ‖q‖ < 1) :
    let s1 : ℕ → ℂ := fun n => ((n + 1 : ℕ) : ℂ) ^ 3 * q ^ (n + 1) / (1 - q ^ (2 * (n + 1)))
    Summable s1 ∧
      (∀ n : ℕ, (1 - q ^ (2 * (n + 1))) ≠ 0) ∧
      q * thetaPsi (q) ^ 8 = ∑' n : ℕ, s1 n := by
  dsimp only
  have hQ : ‖q ^ 2‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg q) hq (by decide)
  have hden (n : ℕ) : 1 - ‖q ^ 2‖ ≤ ‖1 - q ^ (2 * (n + 1))‖ := by
    rw [pow_mul q 2 (n + 1)]
    have hpow : ‖q ^ 2‖ ^ (n + 1) ≤ ‖q ^ 2‖ := by
      rw [pow_succ]
      exact mul_le_of_le_one_left (norm_nonneg _)
        (pow_le_one₀ (norm_nonneg _) hQ.le)
    have h := norm_sub_norm_le (1 : ℂ) ((q ^ 2) ^ (n + 1))
    rw [norm_one, norm_pow] at h
    linarith only [h, hpow]
  refine ⟨?_, ?_, ?_⟩
  · have hg : Summable (fun n : ℕ => (n : ℝ) ^ 3 * ‖q‖ ^ n) :=
      summable_pow_mul_geometric_of_norm_lt_one 3
        (by simpa only [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg q)] using hq)
    have hs : Summable (fun n : ℕ => ((n + 1 : ℕ) : ℝ) ^ 3 * ‖q‖ ^ (n + 1)) :=
      hg.comp_injective (show Function.Injective (fun n : ℕ => n + 1) from
        fun _ _ h => Nat.add_right_cancel h)
    have hm : Summable (fun n : ℕ =>
        ((n + 1 : ℕ) : ℝ) ^ 3 * ‖q‖ ^ (n + 1) / (1 - ‖q ^ 2‖)) := by
      simpa only [div_eq_mul_inv] using hs.mul_right (1 - ‖q ^ 2‖)⁻¹
    apply hm.of_norm_bounded
    intro n
    rw [norm_div, norm_mul, norm_pow, Complex.norm_natCast, norm_pow]
    exact div_le_div_of_nonneg_left (by positivity) (sub_pos.mpr hQ) (hden n)
  · intro n
    exact norm_pos_iff.mp ((sub_pos.mpr hQ).trans_le (hden n))
  · have h := RNotes.PartI.Chapter18.Entry_18_2_7.entry_18_2_7 q hq
    change q * RNotes.PartI.Chapter18.psi q ^ 8 =
      (∑' n : ℕ, (n + 1 : ℕ) ^ 3 * q ^ (n + 1) /
        (1 - q ^ (2 * (n + 1)))) at h
    calc
      q * thetaPsi q ^ 8 = q * RNotes.PartI.Chapter18.psi q ^ 8 := rfl
      _ = (∑' n : ℕ, (n + 1 : ℕ) ^ 3 * q ^ (n + 1) /
        (1 - q ^ (2 * (n + 1)))) := h
      _ = _ := by
        apply tsum_congr
        intro n
        push_cast <;> ring
