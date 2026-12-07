-- Prove2me | solution 1 for RamanujanLostNotebook.PartI.entry_18_2_11
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-06T17:04:54.291468+00:00
-- url     : https://prove2.me/submissions/5efaa3f3-08ab-4ed8-acee-ed81cac2519f

import Definitions.hex_17.hex_1e.Def_RamanujanLostNotebook_PartI_ch18_ch18CubicTheta
import Definitions.hex_da.hex_05.Def_RNotes_PartI_Chapter18_Entry_18_2_11
import Mathlib

/-!
# Prove2Me node `RamanujanLostNotebook.PartI.entry_18_2_11`

Title: Cubic theta fourth power.
Source: G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 18, Entry 18.2.11, p. 403, eq. (1.84); (3.34).
Follows from: `RNotes.PartI.Chapter18.Entry_18_2_11.entry_18_2_11`. Theorem entry_18_2_11 (q : ℂ) proves the statement def `RNotes.PartI.Chapter18.entry11` of Statements.lean, which is the same identity for every complex q with ‖q‖ < 1 (statements compared; the module has no sorry). Confidence: high.
Difference: extra conjuncts. The node also asserts Summable s1, Summable s2 and that every denominator 1 - q ^ (n+1) and 1 - q ^ (3(n+1)) is nonzero; rnote's statement asserts only the identity, written with tsum. rnote has only private summability helpers in the module, so these conjuncts must be proved separately (denominators: ‖q ^ k‖ < 1 for k ≥ 1).
Difference: none in the domain (rnote's printedDomain q is ‖q‖ < 1).
Difference: definitions. ch18CubicTheta q = ∑' v : ℤ × ℤ, q ^ (v.1 ^ 2 + v.1 * v.2 + v.2 ^ 2).toNat (natural exponent); rnote's cubicA q is the same sum with a zpow of the integer form; termwise equal because the form is nonnegative (unchecked in Lean).
-/
namespace RamanujanLostNotebook.PartI

open RNotes RNotes.PartI.Chapter18
open RNotes.PartIII.Chapter06.Entry_6_4_3_Period

end RamanujanLostNotebook.PartI

open RamanujanLostNotebook.PartI
open RNotes RNotes.PartI.Chapter18
open RNotes.PartIII.Chapter06.Entry_6_4_3_Period
theorem solution (q : ℂ) (hq : ‖q‖ < 1) :
    let s1 : ℕ → ℂ := fun n => ((n + 1 : ℕ) : ℂ) ^ 3 * q ^ (n + 1) / (1 - q ^ (n + 1))
    let s2 : ℕ → ℂ := fun n => ((3 * (n + 1) : ℕ) : ℂ) ^ 3 * q ^ (3 * (n + 1)) / (1 - q ^ (3 * (n + 1)))
    Summable s1 ∧
      Summable s2 ∧
      (∀ n : ℕ, (1 - q ^ (n + 1)) ≠ 0) ∧
      (∀ n : ℕ, (1 - q ^ (3 * (n + 1))) ≠ 0) ∧
      ch18CubicTheta q ^ 4 = 1 + 24 * (∑' n : ℕ, s1 n) + 8 * (∑' n : ℕ, s2 n) := by
  dsimp only
  have hL : Summable (fun n : ℕ =>
      (n : ℂ)^3 * q^n / (1-q^n)) := by
    simpa only using! (summable_norm_pow_mul_geometric_div_one_sub 3 hq)
  have hi1 : Function.Injective (fun n : ℕ => n+1) := by
    intro a b h
    change a+1 = b+1 at h
    omega
  have hi2 : Function.Injective (fun n : ℕ => 3*(n+1)) := by
    intro a b h
    change 3*(a+1) = 3*(b+1) at h
    omega
  have hn (k : ℕ) (hk : k ≠ 0) : 1-q^k ≠ 0 := by
    intro he
    have hp : q^k = 1 := (sub_eq_zero.mp he).symm
    have ht : ‖q^k‖ < 1 := by
      rw [norm_pow]
      exact pow_lt_one₀ (norm_nonneg q) hq hk
    rw [hp, norm_one] at ht
    exact (lt_irrefl 1) ht
  refine ⟨hL.comp_injective hi1, hL.comp_injective hi2,
    fun n => hn (n+1) (by omega),
    fun n => hn (3*(n+1)) (by omega), ?_⟩
  have hc : ch18CubicTheta q = RNotes.PartI.Chapter18.cubicA q := by
    unfold ch18CubicTheta RNotes.PartI.Chapter18.cubicA
    apply tsum_congr
    intro p
    have hquad : 0 ≤ p.1^2+p.1*p.2+p.2^2 := by
      nlinarith [sq_nonneg (p.1+p.2), sq_nonneg p.1, sq_nonneg p.2]
    rw [← zpow_natCast, Int.toNat_of_nonneg hquad]
  rw [hc]
  have h := RNotes.PartI.Chapter18.Entry_18_2_11.entry_18_2_11 q hq
  simpa only [Nat.cast_pow] using h
