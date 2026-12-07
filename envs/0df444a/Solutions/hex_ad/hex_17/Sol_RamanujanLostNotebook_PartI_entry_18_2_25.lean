-- Prove2me | solution 1 for RamanujanLostNotebook.PartI.entry_18_2_25
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-06T17:10:24.404053+00:00
-- url     : https://prove2.me/submissions/6dc32f13-c168-4bfa-934c-6bd5d7ff3059

import Definitions.hex_4e.hex_e4.Def_RamanujanLostNotebook_PartI_ch18_ch18Principal
import Definitions.hex_cb.hex_ee.Def_RamanujanLostNotebook_PartI_shared_thetaPhi
import Definitions.hex_4f.hex_0c.Def_RNotes_PartI_Chapter18_Entry_18_2_25
import Mathlib

/-!
# Prove2Me node `RamanujanLostNotebook.PartI.entry_18_2_25`

Title: Squared discriminant-three theta product.
Source: G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 18, Entry 18.2.25, p. 407, eq. (1.62).
Follows from: `RNotes.PartI.Chapter18.Entry_18_2_25.entry_18_2_25`. Theorem entry_18_2_25 (q : ℂ) proves the statement def `RNotes.PartI.Chapter18.entry25` of Statements.lean, which is the same identity for every complex q with ‖q‖ < 1 (statements compared; the module has no sorry). The node's remark that the printed proof has q^(6n+6) for q^(6n+4) concerns the proof, not the formula; rnote states the printed Entry formula. Confidence: high.
Difference: extra conjuncts. The node also asserts Summable s1 and that every denominator 1 - (-q) ^ (n+1) is nonzero; rnote's statement asserts only the identity, written with tsum. rnote has only private summability helpers in the module, so these conjuncts must be proved separately (denominators: ‖q ^ k‖ < 1 for k ≥ 1).
Difference: none in the domain (rnote's printedDomain q is ‖q‖ < 1).
Difference: definitions. thetaPhi q = ∑' n : ℤ, q ^ (n.natAbs ^ 2) uses a natural exponent; rnote's phi q = ∑' n : ℤ, q ^ (n ^ 2) is a zpow with integer exponent; termwise equal since n ^ 2 = ((n.natAbs ^ 2 : ℕ) : ℤ).
Difference: definitions. ch18Principal 3 n = if 3 ∣ n then 0 else 1 vs rnote's principal3 n = if n % 3 = 0 then 0 else 1; equal for every n.
-/
namespace RamanujanLostNotebook.PartI
private theorem entry18_2_25_principal (n : ℕ) :
    ch18Principal 3 n = RNotes.PartI.Chapter18.principal3 n := by
  simp only [ch18Principal, RNotes.PartI.Chapter18.principal3,
    Nat.dvd_iff_mod_eq_zero]

private theorem entry18_2_25_phi (q : ℂ) :
    thetaPhi q = RNotes.PartI.Chapter18.phi q := by
  unfold thetaPhi RNotes.PartI.Chapter18.phi
  apply tsum_congr
  intro n
  have he : ((n.natAbs ^ 2 : ℕ) : ℤ) = n ^ 2 := by
    rw [← Int.natAbs_pow, Int.natAbs_of_nonneg (sq_nonneg n)]
  rw [← zpow_natCast, he]

end RamanujanLostNotebook.PartI

open RamanujanLostNotebook.PartI
theorem solution (q : ℂ) (hq : ‖q‖ < 1) :
    let s1 : ℕ → ℂ := fun n =>
      (ch18Principal 3 (n + 1) : ℂ) * ((n + 1 : ℕ) : ℂ) * q ^ (n + 1) /
        (1 - (-q) ^ (n + 1))
    Summable s1 ∧
      (∀ n : ℕ, (1 - (-q) ^ (n + 1)) ≠ 0) ∧
      thetaPhi q ^ 2 * thetaPhi (q ^ 3) ^ 2 = 1 + 4 * ∑' n : ℕ, s1 n := by
  dsimp only
  simp only [entry18_2_25_principal, entry18_2_25_phi]
  have hneg : ‖-q‖ < 1 := by simpa only [norm_neg] using hq
  refine ⟨?_, ?_, ?_⟩
  · have hL : Summable (fun k : ℕ =>
        (k : ℂ) * (-q) ^ k / (1 - (-q) ^ k)) := by
      simpa only [pow_one] using
        (summable_norm_pow_mul_geometric_div_one_sub (𝕜 := ℂ) 1 (r := -q) hneg)
    have hs : Summable (fun n : ℕ =>
        ((n + 1 : ℕ) : ℂ) * (-q) ^ (n + 1) / (1 - (-q) ^ (n + 1))) :=
      hL.comp_injective (by
        intro i j hij
        change i + 1 = j + 1 at hij
        omega)
    apply hs.norm.of_norm_bounded
    intro n
    by_cases hn : (n + 1) % 3 = 0
    · simp [RNotes.PartI.Chapter18.principal3, hn]
      exact div_nonneg (mul_nonneg (norm_nonneg _) (pow_nonneg (norm_nonneg _) _)) (norm_nonneg _)
    · simp [RNotes.PartI.Chapter18.principal3, hn, norm_div, norm_mul, norm_pow]
  · intro n h
    have hp : ‖(-q) ^ (n + 1)‖ < 1 := by
      rw [norm_pow]
      exact pow_lt_one₀ (norm_nonneg (-q)) hneg (by omega)
    have he : (-q) ^ (n + 1) = 1 := (sub_eq_zero.mp h).symm
    rw [he, norm_one] at hp
    exact (lt_irrefl 1) hp
  · exact RNotes.PartI.Chapter18.Entry_18_2_25.entry_18_2_25 q hq
