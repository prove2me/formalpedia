-- Prove2me | solution 1 for RamanujanLostNotebook.PartI.entry_18_2_8
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-06T17:11:33.192077+00:00
-- url     : https://prove2.me/submissions/ddf4f7b3-105b-467b-844c-e453c83fc4b5

import Definitions.hex_17.hex_1e.Def_RamanujanLostNotebook_PartI_ch18_ch18CubicTheta
import Definitions.hex_bd.hex_d3.Def_RamanujanLostNotebook_PartI_ch18_ch18Legendre
import Definitions.hex_61.hex_0d.Def_RNotes_PartI_Chapter18_Entry_18_2_8
import Mathlib

/-!
# Prove2Me node `RamanujanLostNotebook.PartI.entry_18_2_8`

Title: Cubic theta character expansion.
Source: G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 18, Entry 18.2.8, p. 402, eq. (1.81); (3.31).
Follows from: `RNotes.PartI.Chapter18.Entry_18_2_8.entry_18_2_8`. Theorem entry_18_2_8 (q : ℂ) proves the statement def `RNotes.PartI.Chapter18.entry08` of Statements.lean, which is the same identity for every complex q with ‖q‖ < 1 (statements compared; the module has no sorry). Confidence: high.
Difference: extra conjuncts. The node also asserts Summable s1 and that every denominator 1 - q ^ (n+1) is nonzero; rnote's statement asserts only the identity, written with tsum. rnote has only private summability helpers in the module, so these conjuncts must be proved separately (denominators: ‖q ^ k‖ < 1 for k ≥ 1).
Difference: none in the domain (rnote's printedDomain q is ‖q‖ < 1).
Difference: definitions. ch18CubicTheta q = ∑' v : ℤ × ℤ, q ^ (v.1 ^ 2 + v.1 * v.2 + v.2 ^ 2).toNat (natural exponent); rnote's cubicA q is the same sum with a zpow of the integer form; termwise equal because the form is nonnegative (unchecked in Lean).
Difference: definitions. ch18Legendre 3 n (residue test by squares mod 3) vs rnote's chi3 n (explicit residue table); they agree for every n by a finite check on n % 3 (unchecked in Lean).
-/
namespace RamanujanLostNotebook.PartI
private theorem entry_18_2_8_legendre_three (n : ℕ) :
    ch18Legendre 3 n = RNotes.PartI.Chapter18.chi3 n := by
  classical
  unfold ch18Legendre RNotes.PartI.Chapter18.chi3
  have hn : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 := by omega
  rcases hn with h | h | h
  · simp [h]
  · have hs : ∃ k ∈ Finset.range 3, k ^ 2 % 3 = (1 : ℕ) :=
      ⟨1, by norm_num, by norm_num⟩
    simp only [h, if_neg (by decide : (1 : ℕ) ≠ 0),
      if_pos hs, if_pos (rfl : (1 : ℕ) = 1), if_true]
  · have hs : ¬ ∃ k ∈ Finset.range 3, k ^ 2 % 3 = (2 : ℕ) := by
      rintro ⟨k, hk, hk'⟩
      have hklt : k < 3 := Finset.mem_range.mp hk
      have hc : k = 0 ∨ k = 1 ∨ k = 2 := by omega
      rcases hc with rfl | rfl | rfl <;> norm_num at hk'
    simp only [h, if_neg (by decide : (2 : ℕ) ≠ 0),
      if_neg hs, if_neg (by decide : (2 : ℕ) ≠ 1),
      if_pos (rfl : (2 : ℕ) = 2), if_true]

end RamanujanLostNotebook.PartI

open RamanujanLostNotebook.PartI
theorem solution (q : ℂ) (hq : ‖q‖ < 1) :
    let s1 : ℕ → ℂ := fun n => (ch18Legendre 3 (n + 1) : ℂ) * q ^ (n + 1) / (1 - q ^ (n + 1))
    Summable s1 ∧
      (∀ n : ℕ, (1 - q ^ (n + 1)) ≠ 0) ∧
      ch18CubicTheta q = 1 + 6 * ∑' n : ℕ, s1 n := by
  classical
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · have hs : Summable (fun n : ℕ => q ^ n / (1 - q ^ n)) := by
      simpa using
        (summable_norm_pow_mul_geometric_div_one_sub (𝕜 := ℂ) 0 (r := q) hq)
    have hchi (n : ℕ) : ‖(RNotes.PartI.Chapter18.chi3 n : ℂ)‖ ≤ 1 := by
      unfold RNotes.PartI.Chapter18.chi3
      split_ifs <;> norm_num
    have hL : Summable (fun n : ℕ =>
        (ch18Legendre 3 n : ℂ) * q ^ n / (1 - q ^ n)) := by
      apply hs.norm.of_norm_bounded
      intro n
      rw [entry_18_2_8_legendre_three, mul_div_assoc, norm_mul]
      calc
        _ ≤ 1 * ‖q ^ n / (1 - q ^ n)‖ :=
          mul_le_mul_of_nonneg_right (hchi n) (norm_nonneg _)
        _ = _ := one_mul _
    have hinj : Function.Injective (fun n : ℕ => n + 1) := by
      intro i j hij
      change i + 1 = j + 1 at hij
      omega
    exact hL.comp_injective hinj
  · intro n h
    have hp : ‖q ^ (n + 1)‖ < 1 := by
      rw [norm_pow]
      exact pow_lt_one₀ (norm_nonneg q) hq (by omega)
    rw [(sub_eq_zero.mp h).symm, norm_one] at hp
    exact (lt_irrefl 1) hp
  · have ht : ch18CubicTheta q = RNotes.PartI.Chapter18.cubicA q := by
      unfold ch18CubicTheta RNotes.PartI.Chapter18.cubicA
      apply tsum_congr
      intro p
      have hp : 0 ≤ p.1 ^ 2 + p.1 * p.2 + p.2 ^ 2 := by
        nlinarith only [sq_nonneg (p.1 + p.2), sq_nonneg p.1, sq_nonneg p.2]
      rw [← zpow_natCast, Int.toNat_of_nonneg hp]
    have he := RNotes.PartI.Chapter18.Entry_18_2_8.entry_18_2_8 q
    unfold RNotes.PartI.Chapter18.entry08 at he
    have hmain := he hq
    rw [ht]
    simpa only [entry_18_2_8_legendre_three] using hmain
