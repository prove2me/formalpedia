-- Prove2me | solution 1 for RamanujanLostNotebook.PartI.entry_18_2_4
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-06T17:10:52.505754+00:00
-- url     : https://prove2.me/submissions/3cf235a0-e966-4fe9-8817-19c41112451b

import Definitions.hex_24.hex_2d.Def_RamanujanLostNotebook_PartI_shared_thetaPsi
import Definitions.hex_22.hex_85.Def_RNotes_PartI_Chapter18_Entry_18_2_4
import Mathlib

/-!
# Prove2Me node `RamanujanLostNotebook.PartI.entry_18_2_4`

Title: Two-triangle Lambert series.
Source: G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 18, Entry 18.2.4, p. 397, eq. (3.21).
Follows from: `RNotes.PartI.Chapter18.Entry_18_2_4.entry_18_2_4`. Theorem entry_18_2_4 (q : ℂ) proves the statement def `RNotes.PartI.Chapter18.entry04` of Statements.lean, which is the same identity for every complex q with ‖q‖ < 1 (statements compared; the module has no sorry). Confidence: high.
Difference: extra conjuncts. The node also asserts Summable s1 and that every denominator 1 - q ^ (4n+2) is nonzero; rnote's statement asserts only the identity, written with tsum. rnote has only private summability helpers in the module, so these conjuncts must be proved separately (denominators: ‖q ^ k‖ < 1 for k ≥ 1).
Difference: none in the domain (rnote's printedDomain q is ‖q‖ < 1).
Difference: none for psi (thetaPsi and rnote's psi have the same defining series ∑' n : ℕ, q ^ (n * (n + 1) / 2)).
-/
namespace RamanujanLostNotebook.PartI
end RamanujanLostNotebook.PartI

open RamanujanLostNotebook.PartI
theorem solution (q : ℂ) (hq : ‖q‖ < 1) :
    let s1 : ℕ → ℂ := fun n => (-1 : ℂ) ^ n * q ^ (2 * n) / (1 - q ^ (4 * n + 2))
    Summable s1 ∧
      (∀ n : ℕ, (1 - q ^ (4 * n + 2)) ≠ 0) ∧
      thetaPsi (q ^ 4) ^ 2 = ∑' n : ℕ, s1 n := by
  have hgap : 0 < 1 - ‖q‖ := sub_pos.mpr hq
  have hbound (n : ℕ) : 1 - ‖q‖ ≤ ‖(1 : ℂ) - q ^ (4 * n + 2)‖ := by
    have hp : ‖q ^ (4 * n + 2)‖ ≤ ‖q‖ := by
      rw [norm_pow]
      exact pow_le_of_le_one (norm_nonneg q) hq.le (by omega)
    have ht := norm_sub_norm_le (1 : ℂ) (q ^ (4 * n + 2))
    rw [norm_one] at ht
    linarith
  have hne (n : ℕ) : (1 - q ^ (4 * n + 2)) ≠ 0 := by
    intro hz
    have h := hbound n
    rw [hz, norm_zero] at h
    linarith
  have hratio : ‖q‖ ^ 2 < 1 :=
    pow_lt_one₀ (norm_nonneg q) hq (by decide)
  have hs : Summable (fun n : ℕ => (‖q‖ ^ 2) ^ n) :=
    summable_geometric_of_lt_one (pow_nonneg (norm_nonneg q) 2) hratio
  refine ⟨?_, hne, ?_⟩
  · refine Summable.of_norm_bounded
      (g := fun n : ℕ => (1 - ‖q‖)⁻¹ * (‖q‖ ^ 2) ^ n)
      (Summable.mul_left _ hs) ?_
    intro n
    change ‖(-1 : ℂ) ^ n * q ^ (2 * n) / (1 - q ^ (4 * n + 2))‖ ≤ _
    calc
      ‖(-1 : ℂ) ^ n * q ^ (2 * n) / (1 - q ^ (4 * n + 2))‖ =
          (‖q‖ ^ 2) ^ n / ‖1 - q ^ (4 * n + 2)‖ := by
            simp only [norm_div, norm_mul, norm_pow, norm_neg, norm_one, one_pow,
              one_mul, pow_mul]
      _ ≤ (‖q‖ ^ 2) ^ n / (1 - ‖q‖) :=
        div_le_div_of_nonneg_left (pow_nonneg (pow_nonneg (norm_nonneg q) 2) n)
          hgap (hbound n)
      _ = (1 - ‖q‖)⁻¹ * (‖q‖ ^ 2) ^ n := by
        rw [div_eq_mul_inv, mul_comm]
  · change RNotes.PartI.Chapter18.psi (q ^ 4) ^ 2 =
      ∑' n : ℕ, ((-1 : ℂ) ^ n * q ^ (2 * n) / (1 - q ^ (4 * n + 2)))
    exact RNotes.PartI.Chapter18.Entry_18_2_4.entry_18_2_4 q hq
