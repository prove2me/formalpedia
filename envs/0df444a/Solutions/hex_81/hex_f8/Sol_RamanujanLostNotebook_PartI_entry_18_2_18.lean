-- Prove2me | solution 1 for RamanujanLostNotebook.PartI.entry_18_2_18
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-05T20:26:05.202964+00:00
-- url     : https://prove2.me/submissions/28b0b72c-21fa-45bd-ba2a-6845f79dc49f

import Definitions.hex_24.hex_2d.Def_RamanujanLostNotebook_PartI_shared_thetaPsi
import Definitions.hex_d5.hex_28.Def_RNotes_PartI_Chapter18_Entry_18_2_18
import Definitions.hex_55.hex_92.Def_RNotes_PartII_Chapter01_Entry_1_6_6
import Definitions.hex_33.hex_a8.Def_RNotes_Foundation_AnalyticQBinomial
import Mathlib.NumberTheory.TsumDivisorsAntidiagonal
import Mathlib

/-!
# Prove2Me node `RamanujanLostNotebook.PartI.entry_18_2_18`

Title: Psi cube quotient.
Source: G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 18, Entry 18.2.18, p. 405, eq. (1.31); (3.61).
Follows from: theorem `RNotes.PartI.Chapter18.Entry_18_2_18.entry_18_2_18` (module `RNotes.PartI.Chapter18.Entry_18_2_18`), which proves statement `RNotes.PartI.Chapter18.entry18` of `RNotes.PartI.Chapter18.Statements` for every complex q.
Difference: extra conjuncts. The node also asserts Summable s1, Summable s2 and that every denominator is nonzero; rnote's statement asserts only the identity, written with tsum. rnote has only private summability helpers in the module, so these conjuncts must be proved separately (denominators: ‖q ^ k‖ < 1 for k ≥ 1).
Difference: extra conjunct thetaPsi (q ^ 3) ≠ 0. rnote's identity uses division without this (Lean's x / 0 = 0); the nonvanishing (product form of the theta function) appears in the rnote module only through private helpers, so it must be proved separately.
Difference: sum form. rnote has one tsum of the difference, ∑' n, (s1 n - s2 n); the node has the difference of two tsums (tsum_sub, using the two Summable conjuncts).
Difference: none in the domain (rnote's printedDomain q is ‖q‖ < 1).
Difference: none for psi (thetaPsi and rnote's psi have the same defining series).
-/
namespace RamanujanLostNotebook.PartI
private theorem entry18_2_18_psi_ne (z : ℂ) (hz : ‖z‖ < 1) :
    thetaPsi z ≠ 0 := by
  change RNotes.PartII.Chapter01.Entry_1_6_6.psi z ≠ 0
  have hz2 : ‖z ^ 2‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg z) hz (by decide)
  have hneg : ‖-z‖ < 1 := by simpa only [norm_neg] using hz
  rw [RNotes.PartII.Chapter01.Entry_1_6_6.psi_eq_gaussProduct z hz]
  exact mul_ne_zero
    (RNotes.qPochhammerInfinity_ne_zero_of_norm_lt_one (z ^ 2) (z ^ 2) hz2 hz2)
    (RNotes.qPochhammerInfinity_ne_zero_of_norm_lt_one (-z) z hneg hz)

end RamanujanLostNotebook.PartI

open RamanujanLostNotebook.PartI
theorem solution (q : ℂ) (hq : ‖q‖ < 1) :
    let s1 : ℕ → ℂ := fun n => q ^ (6 * n + 1) / (1 - q ^ (6 * n + 1))
    let s2 : ℕ → ℂ := fun n => q ^ (6 * n + 5) / (1 - q ^ (6 * n + 5))
    Summable s1 ∧
      Summable s2 ∧
      (∀ n : ℕ, (1 - q ^ (6 * n + 1)) ≠ 0) ∧
      (∀ n : ℕ, (1 - q ^ (6 * n + 5)) ≠ 0) ∧
      thetaPsi (q ^ 3) ≠ 0 ∧
      thetaPsi (q) ^ 3 / thetaPsi (q ^ 3) = 1 + 3 * ((∑' n : ℕ, s1 n) - (∑' n : ℕ, s2 n)) := by
  dsimp only
  have hL : Summable (fun k : ℕ => q ^ k / (1 - q ^ k)) := by
    simpa using
      (summable_norm_pow_mul_geometric_div_one_sub (𝕜 := ℂ) 0 (r := q) hq)
  have hs1 : Summable (fun n : ℕ =>
      q ^ (6 * n + 1) / (1 - q ^ (6 * n + 1))) :=
    hL.comp_injective (by
      intro i j hij
      change 6 * i + 1 = 6 * j + 1 at hij
      omega)
  have hs2 : Summable (fun n : ℕ =>
      q ^ (6 * n + 5) / (1 - q ^ (6 * n + 5))) :=
    hL.comp_injective (by
      intro i j hij
      change 6 * i + 5 = 6 * j + 5 at hij
      omega)
  have hden (k : ℕ) (hk : k ≠ 0) : 1 - q ^ k ≠ 0 := by
    intro h
    have hp : ‖q ^ k‖ < 1 := by
      rw [norm_pow]
      exact pow_lt_one₀ (norm_nonneg q) hq hk
    have he : q ^ k = 1 := (sub_eq_zero.mp h).symm
    rw [he, norm_one] at hp
    exact (lt_irrefl 1) hp
  have hq3 : ‖q ^ 3‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg q) hq (by decide)
  refine ⟨hs1, hs2, fun n => hden (6 * n + 1) (by omega),
    fun n => hden (6 * n + 5) (by omega),
    entry18_2_18_psi_ne (q ^ 3) hq3, ?_⟩
  rw [← hs1.tsum_sub hs2]
  exact RNotes.PartI.Chapter18.Entry_18_2_18.entry_18_2_18 q hq
