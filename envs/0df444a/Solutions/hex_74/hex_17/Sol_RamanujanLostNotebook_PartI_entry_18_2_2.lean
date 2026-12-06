-- Prove2me | solution 1 for RamanujanLostNotebook.PartI.entry_18_2_2
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-06T07:11:11.20563+00:00
-- url     : https://prove2.me/submissions/4131da64-adb9-42f2-aef8-2d4c1c748de2

import Definitions.hex_cb.hex_ee.Def_RamanujanLostNotebook_PartI_shared_thetaPhi
import Definitions.hex_3a.hex_94.Def_RNotes_PartI_Chapter18_Entry_18_2_2
import Mathlib

/-!
# Prove2Me node `RamanujanLostNotebook.PartI.entry_18_2_2`

Title: Six-square theta power.
Source: G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 18, Entry 18.2.2, p. 396, eq. (1.13); (3.13).
Follows from: theorem `RNotes.PartI.Chapter18.Entry_18_2_2.entry_18_2_2` (module `RNotes.PartI.Chapter18.Entry_18_2_2`), which proves statement `RNotes.PartI.Chapter18.entry02` of `RNotes.PartI.Chapter18.Statements` for every complex q.
Difference: extra conjuncts. The node also asserts Summable s1, Summable s2 and that every denominator is nonzero; rnote's statement asserts only the identity, written with tsum. rnote has only private summability helpers in the module, so these conjuncts must be proved separately (denominators: ‖q ^ k‖ < 1 for k ≥ 1).
Difference: none in the domain (rnote's printedDomain q is ‖q‖ < 1).
Difference: definitions. thetaPhi q = ∑' n : ℤ, q ^ (n.natAbs ^ 2) uses a natural exponent; rnote's phi q = ∑' n : ℤ, q ^ (n ^ 2) is a zpow with integer exponent; termwise equal since n ^ 2 = ((n.natAbs ^ 2 : ℕ) : ℤ).
-/
namespace RamanujanLostNotebook.PartI
end RamanujanLostNotebook.PartI

open RamanujanLostNotebook.PartI
theorem solution (q : ℂ) (hq : ‖q‖ < 1) :
    let s1 : ℕ → ℂ := fun n => (-1 : ℂ) ^ n * ((2 * n + 1 : ℕ) : ℂ) ^ 2 * q ^ (2 * n + 1) / (1 - q ^ (2 * n + 1))
    let s2 : ℕ → ℂ := fun n => ((n + 1 : ℕ) : ℂ) ^ 2 * q ^ (n + 1) / (1 + q ^ (2 * (n + 1)))
    Summable s1 ∧
      Summable s2 ∧
      (∀ n : ℕ, (1 - q ^ (2 * n + 1)) ≠ 0) ∧
      (∀ n : ℕ, (1 + q ^ (2 * (n + 1))) ≠ 0) ∧
      thetaPhi (q) ^ 6 = 1 - 4 * (∑' n : ℕ, s1 n) + 16 * (∑' n : ℕ, s2 n) := by
  dsimp only
  have hpos : 0 < 1 - ‖q‖ := sub_pos.mpr hq
  have hpow (k : ℕ) (hk : 0 < k) : ‖q‖ ^ k ≤ ‖q‖ := by
    cases k with
    | zero => omega
    | succ m =>
      rw [pow_succ]
      exact mul_le_of_le_one_left (norm_nonneg q)
        (pow_le_one₀ (norm_nonneg q) hq.le)
  have hdenSub (k : ℕ) (hk : 0 < k) : 1 - ‖q‖ ≤ ‖1 - q ^ k‖ := by
    have h := norm_sub_norm_le (1 : ℂ) (q ^ k)
    rw [norm_one, norm_pow] at h
    linarith [hpow k hk]
  have hdenAdd (k : ℕ) (hk : 0 < k) : 1 - ‖q‖ ≤ ‖1 + q ^ k‖ := by
    have h := norm_sub_norm_le (1 : ℂ) (-(q ^ k))
    simp only [norm_one, norm_neg, norm_pow, sub_neg_eq_add] at h
    linarith [hpow k hk]
  have hgeom : Summable (fun n : ℕ => (n : ℝ)^2 * ‖q‖^n) :=
    summable_pow_mul_geometric_of_norm_lt_one 2
      (by simpa [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg q)] using hq)
  have hmajor : Summable (fun n : ℕ => (n : ℝ)^2 * ‖q‖^n / (1 - ‖q‖)) := by
    simpa only [div_eq_mul_inv] using hgeom.mul_right (1 - ‖q‖)⁻¹
  have hmajor1 : Summable (fun n : ℕ =>
      ((2 * n + 1 : ℕ) : ℝ)^2 * ‖q‖^(2 * n + 1) / (1 - ‖q‖)) :=
    hmajor.comp_injective (show Function.Injective (fun n : ℕ => 2 * n + 1) from by
      intro i j hij
      change 2 * i + 1 = 2 * j + 1 at hij
      omega)
  have hmajor2 : Summable (fun n : ℕ =>
      ((n + 1 : ℕ) : ℝ)^2 * ‖q‖^(n + 1) / (1 - ‖q‖)) :=
    hmajor.comp_injective (show Function.Injective (fun n : ℕ => n + 1) from by
      intro i j hij
      change i + 1 = j + 1 at hij
      omega)
  refine ⟨hmajor1.of_norm_bounded ?_, hmajor2.of_norm_bounded ?_, ?_, ?_, ?_⟩
  · intro n
    simp only [norm_div, norm_mul, norm_pow, norm_neg, norm_one, one_pow,
      one_mul, Complex.norm_natCast]
    exact div_le_div_of_nonneg_left (by positivity) hpos
      (hdenSub (2 * n + 1) (by omega))
  · intro n
    simp only [norm_div, norm_mul, norm_pow, Complex.norm_natCast]
    exact div_le_div_of_nonneg_left (by positivity) hpos
      (hdenAdd (2 * (n + 1)) (by omega))
  · intro n
    exact norm_pos_iff.mp (hpos.trans_le (hdenSub (2 * n + 1) (by omega)))
  · intro n
    exact norm_pos_iff.mp (hpos.trans_le (hdenAdd (2 * (n + 1)) (by omega)))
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
    have hid := RNotes.PartI.Chapter18.Entry_18_2_2.entry_18_2_2 q hq
    change RNotes.PartI.Chapter18.phi q ^ 6 =
      1 - 4 * (∑' n : ℕ, ((-1 : ℂ)^n * (2*n+1 : ℕ)^2 *
        q^(2*n+1) / (1-q^(2*n+1)))) +
      16 * (∑' n : ℕ, ((n+1 : ℕ)^2 * q^(n+1) /
        (1+q^(2*(n+1))))) at hid
    first
    | exact hid
    | (push_cast at hid ⊢ <;> exact hid)
