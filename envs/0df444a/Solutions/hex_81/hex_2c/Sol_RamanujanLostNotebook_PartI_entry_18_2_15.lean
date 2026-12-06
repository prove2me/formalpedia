-- Prove2me | solution 1 for RamanujanLostNotebook.PartI.entry_18_2_15
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-06T07:10:56.564394+00:00
-- url     : https://prove2.me/submissions/7e294958-b143-46d6-86b5-fc64d0fa9ebf

import Definitions.hex_4e.hex_e4.Def_RamanujanLostNotebook_PartI_ch18_ch18Principal
import Definitions.hex_52.hex_ed.Def_RamanujanLostNotebook_PartI_ch18_ch18Theta7
import Definitions.hex_18.hex_8d.Def_RNotes_PartI_Chapter18_Entry_18_2_15
import Mathlib

/-!
# Prove2Me node `RamanujanLostNotebook.PartI.entry_18_2_15`

Title: Square of the discriminant-seven theta.
Source: G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 18, Entry 18.2.15, p. 405, eq. (1.92); (3.42).
Follows from: theorem `RNotes.PartI.Chapter18.Entry_18_2_15.entry_18_2_15` (module `RNotes.PartI.Chapter18.Entry_18_2_15`), which proves statement `RNotes.PartI.Chapter18.entry15` of `RNotes.PartI.Chapter18.Statements` for every complex q.
Difference: extra conjuncts. The node also asserts Summable s1 and that every denominator is nonzero; rnote's statement asserts only the identity, written with tsum. rnote has only private summability helpers in the module, so these conjuncts must be proved separately (denominators: ‖q ^ k‖ < 1 for k ≥ 1).
Difference: none in the domain (rnote's printedDomain q is ‖q‖ < 1).
Difference: definitions. ch18Theta7 q = ∑' v : ℤ × ℤ, q ^ (m^2 + m*n + 2*n^2).toNat (natural exponent); rnote's thetaT q is the same sum with zpow of the integer form; termwise equal because the form is nonnegative (unchecked in Lean).
Difference: definitions. ch18Principal 7 n (0 iff 7 ∣ n, else 1) vs rnote's principal7 n (0 iff n % 7 = 0, else 1); equal by Nat.dvd_iff_mod_eq_zero.
-/
namespace RamanujanLostNotebook.PartI
private theorem entry18_2_15_principal (n : ℕ) :
    ch18Principal 7 n = RNotes.PartI.Chapter18.principal7 n := by
  simp only [ch18Principal, RNotes.PartI.Chapter18.principal7,
    Nat.dvd_iff_mod_eq_zero]

private theorem entry18_2_15_theta (q : ℂ) :
    ch18Theta7 q = RNotes.PartI.Chapter18.thetaT q := by
  unfold ch18Theta7 RNotes.PartI.Chapter18.thetaT
  apply tsum_congr
  intro v
  have hv : 0 ≤ v.1 ^ 2 + v.1 * v.2 + 2 * v.2 ^ 2 := by
    nlinarith only [sq_nonneg (2 * v.1 + v.2), sq_nonneg v.2]
  rw [← zpow_natCast, Int.toNat_of_nonneg hv]

end RamanujanLostNotebook.PartI

open RamanujanLostNotebook.PartI
theorem solution (q : ℂ) (hq : ‖q‖ < 1) :
    let s1 : ℕ → ℂ := fun n => (ch18Principal 7 (n + 1) : ℂ) * ((n + 1 : ℕ) : ℂ) * q ^ (n + 1) / (1 - q ^ (n + 1))
    Summable s1 ∧
      (∀ n : ℕ, (1 - q ^ (n + 1)) ≠ 0) ∧
      ch18Theta7 q ^ 2 = 1 + 4 * ∑' n : ℕ, s1 n := by
  dsimp only
  simp only [entry18_2_15_principal, entry18_2_15_theta]
  refine ⟨?_, ?_, ?_⟩
  · have hL : Summable (fun k : ℕ => (k : ℂ) * q ^ k / (1 - q ^ k)) := by
      simpa only [pow_one] using
        (summable_norm_pow_mul_geometric_div_one_sub (𝕜 := ℂ) 1 (r := q) hq)
    have hs : Summable (fun n : ℕ =>
        ((n + 1 : ℕ) : ℂ) * q ^ (n + 1) / (1 - q ^ (n + 1))) :=
      hL.comp_injective (by
        intro i j hij
        change i + 1 = j + 1 at hij
        omega)
    apply hs.norm.of_norm_bounded
    intro n
    by_cases hn : (n + 1) % 7 = 0 <;>
      simp [RNotes.PartI.Chapter18.principal7, hn] <;> positivity
  · intro n h
    have hp : ‖q ^ (n + 1)‖ < 1 := by
      rw [norm_pow]
      exact pow_lt_one₀ (norm_nonneg q) hq (by omega)
    have he : q ^ (n + 1) = 1 := (sub_eq_zero.mp h).symm
    rw [he, norm_one] at hp
    exact (lt_irrefl 1) hp
  · exact RNotes.PartI.Chapter18.Entry_18_2_15.entry_18_2_15 q hq
