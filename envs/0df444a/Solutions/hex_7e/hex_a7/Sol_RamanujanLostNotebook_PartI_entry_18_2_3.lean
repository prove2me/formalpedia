-- Prove2me | solution 1 for RamanujanLostNotebook.PartI.entry_18_2_3
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-06T17:10:37.90867+00:00
-- url     : https://prove2.me/submissions/f7a6f25a-2c3a-4a78-b17f-f4144a9107fc

import Definitions.hex_cb.hex_ee.Def_RamanujanLostNotebook_PartI_shared_thetaPhi
import Definitions.hex_89.hex_43.Def_RNotes_PartI_Chapter18_Entry_18_2_3
import Mathlib

/-!
# Prove2Me node `RamanujanLostNotebook.PartI.entry_18_2_3`

Title: Eight-square theta power.
Source: G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 18, Entry 18.2.3, p. 397, eq. (1.14); (3.14).
Follows from: `RNotes.PartI.Chapter18.Entry_18_2_3.entry_18_2_3`. Theorem entry_18_2_3 (q : ℂ) proves the statement def `RNotes.PartI.Chapter18.entry03` of Statements.lean, which is the same identity for every complex q with ‖q‖ < 1 (statements compared; the module has no sorry). Confidence: high.
Difference: extra conjuncts. The node also asserts Summable s1 and that every denominator 1 - (-q) ^ (n+1) is nonzero; rnote's statement asserts only the identity, written with tsum. rnote has only private summability helpers in the module, so these conjuncts must be proved separately (denominators: ‖q ^ k‖ < 1 for k ≥ 1).
Difference: none in the domain (rnote's printedDomain q is ‖q‖ < 1).
Difference: definitions. thetaPhi q = ∑' n : ℤ, q ^ (n.natAbs ^ 2) uses a natural exponent; rnote's phi q = ∑' n : ℤ, q ^ (n ^ 2) is a zpow with integer exponent; termwise equal since n ^ 2 = ((n.natAbs ^ 2 : ℕ) : ℤ).
-/
namespace RamanujanLostNotebook.PartI
end RamanujanLostNotebook.PartI

open RamanujanLostNotebook.PartI
theorem solution (q : ℂ) (hq : ‖q‖ < 1) :
    let s1 : ℕ → ℂ := fun n => ((n + 1 : ℕ) : ℂ) ^ 3 * q ^ (n + 1) / (1 - (-q) ^ (n + 1))
    Summable s1 ∧
      (∀ n : ℕ, (1 - (-q) ^ (n + 1)) ≠ 0) ∧
      thetaPhi (q) ^ 8 = 1 + 16 * ∑' n : ℕ, s1 n := by
  dsimp only
  have hpos : 0 < 1 - ‖q‖ := sub_pos.mpr hq
  have hden (n : ℕ) : 1 - ‖q‖ ≤ ‖1 - (-q) ^ (n + 1)‖ := by
    have hpow : ‖q‖ ^ (n + 1) ≤ ‖q‖ := by
      rw [pow_succ]
      exact mul_le_of_le_one_left (norm_nonneg q)
        (pow_le_one₀ (norm_nonneg q) hq.le)
    have h := norm_sub_norm_le (1 : ℂ) ((-q) ^ (n + 1))
    simp only [norm_one, norm_pow, norm_neg] at h
    linarith
  have hgeom : Summable (fun n : ℕ => (n : ℝ)^3 * ‖q‖^n) :=
    summable_pow_mul_geometric_of_norm_lt_one 3
      (by simpa [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg q)] using hq)
  have hmajor : Summable (fun n : ℕ =>
      (n : ℝ)^3 * ‖q‖^n / (1 - ‖q‖)) := by
    simpa only [div_eq_mul_inv] using hgeom.mul_right (1 - ‖q‖)⁻¹
  have hshift : Summable (fun n : ℕ =>
      ((n + 1 : ℕ) : ℝ)^3 * ‖q‖^(n + 1) / (1 - ‖q‖)) :=
    hmajor.comp_injective (show Function.Injective (fun n : ℕ => n + 1) from by
      intro i j hij
      change i + 1 = j + 1 at hij
      omega)
  refine ⟨hshift.of_norm_bounded ?_, ?_, ?_⟩
  · intro n
    simp only [norm_div, norm_mul, norm_pow, Complex.norm_natCast]
    exact div_le_div_of_nonneg_left (by positivity) hpos (hden n)
  · intro n
    exact norm_pos_iff.mp (hpos.trans_le (hden n))
  · have hphi : thetaPhi q = RNotes.PartI.Chapter18.phi q := by
      unfold thetaPhi RNotes.PartI.Chapter18.phi
      apply tsum_congr
      intro n
      have hn : ((n.natAbs ^ 2 : ℕ) : ℤ) = n ^ 2 := by
        first
        | (push_cast <;> exact sq_abs n)
        | (rw [Nat.cast_pow]
           obtain h | h := Int.natAbs_eq n <;>
             nlinarith only [congrArg (fun z : ℤ => z ^ 2) h])
      rw [← zpow_natCast, hn]
    rw [hphi]
    have hid := RNotes.PartI.Chapter18.Entry_18_2_3.entry_18_2_3 q hq
    change RNotes.PartI.Chapter18.phi q ^ 8 =
      1 + 16 * (∑' n : ℕ, ((n + 1 : ℕ)^3 * q^(n+1) /
        (1-(-q)^(n+1)))) at hid
    first
    | exact hid
    | (push_cast at hid ⊢ <;> exact hid)
