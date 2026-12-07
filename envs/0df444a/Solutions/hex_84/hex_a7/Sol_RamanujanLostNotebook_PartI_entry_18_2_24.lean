-- Prove2me | solution 1 for RamanujanLostNotebook.PartI.entry_18_2_24
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-06T17:08:52.345476+00:00
-- url     : https://prove2.me/submissions/c21a73f3-0848-45b3-bfae-b50273bbd61b

import Definitions.hex_bd.hex_d3.Def_RamanujanLostNotebook_PartI_ch18_ch18Legendre
import Definitions.hex_cb.hex_ee.Def_RamanujanLostNotebook_PartI_shared_thetaPhi
import Definitions.hex_e1.hex_76.Def_RNotes_PartI_Chapter18_Entry_18_2_24
import Mathlib

/-!
# Prove2Me node `RamanujanLostNotebook.PartI.entry_18_2_24`

Title: Discriminant-three product of phi.
Source: G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 18, Entry 18.2.24, p. 407, eq. (1.61).
Follows from: `RNotes.PartI.Chapter18.Entry_18_2_24.entry_18_2_24`. Theorem entry_18_2_24 (q : ℂ) proves the statement def `RNotes.PartI.Chapter18.entry24` of Statements.lean, which is the same identity for every complex q with ‖q‖ < 1 (statements compared; the module has no sorry). Confidence: high.
Difference: extra conjuncts. The node also asserts Summable s1 and that every denominator 1 + (-q) ^ (n+1) is nonzero; rnote's statement asserts only the identity, written with tsum. rnote has only private summability helpers in the module, so these conjuncts must be proved separately (denominators: ‖q ^ k‖ < 1 for k ≥ 1).
Difference: none in the domain (rnote's printedDomain q is ‖q‖ < 1).
Difference: definitions. thetaPhi q = ∑' n : ℤ, q ^ (n.natAbs ^ 2) uses a natural exponent; rnote's phi q = ∑' n : ℤ, q ^ (n ^ 2) is a zpow with integer exponent; termwise equal since n ^ 2 = ((n.natAbs ^ 2 : ℕ) : ℤ).
Difference: definitions. ch18Legendre 3 n (residue test by squares mod 3) vs rnote's chi3 n (explicit residue table); they agree for every n by a finite check on n % 3 (unchecked in Lean).
-/
namespace RamanujanLostNotebook.PartI
end RamanujanLostNotebook.PartI

open RamanujanLostNotebook.PartI
theorem solution (q : ℂ) (hq : ‖q‖ < 1) :
    let s1 : ℕ → ℂ := fun n => (ch18Legendre 3 (n + 1) : ℂ) * q ^ (n + 1) / (1 + (-q) ^ (n + 1))
    Summable s1 ∧
      (∀ n : ℕ, (1 + (-q) ^ (n + 1)) ≠ 0) ∧
      thetaPhi (q) * thetaPhi (q ^ 3) = 1 + 2 * ∑' n : ℕ, s1 n := by
  classical
  dsimp only
  have hsq (r : ℕ) :
      (∃ k ∈ Finset.range 3, k ^ 2 % 3 = r) ↔ r = 0 ∨ r = 1 := by
    constructor
    · rintro ⟨k, hk, he⟩
      have hk' : k < 3 := Finset.mem_range.mp hk
      interval_cases k <;> norm_num at he ⊢ <;> omega
    · rintro (rfl | rfl)
      · exact ⟨0, by decide, by decide⟩
      · exact ⟨1, by decide, by decide⟩
  have hleg (n : ℕ) : ch18Legendre 3 n = RNotes.PartI.Chapter18.chi3 n := by
    have hlt : n % 3 < 3 := Nat.mod_lt _ (by decide)
    have hcases : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 := by omega
    simp only [ch18Legendre, RNotes.PartI.Chapter18.chi3, hsq]
    rcases hcases with h | h | h <;> simp [h]
  have hphi (z : ℂ) : thetaPhi z = RNotes.PartI.Chapter18.phi z := by
    unfold thetaPhi RNotes.PartI.Chapter18.phi
    apply tsum_congr
    intro n
    have hn : ((n.natAbs ^ 2 : ℕ) : ℤ) = n ^ 2 := by
      push_cast
      exact sq_abs n
    rw [← zpow_natCast, hn]
  have hpos : 0 < 1 - ‖q‖ := sub_pos.mpr hq
  have hden (n : ℕ) : 1 - ‖q‖ ≤ ‖1 + (-q) ^ (n + 1)‖ := by
    have hpow : ‖q‖ ^ (n + 1) ≤ ‖q‖ := by
      rw [pow_succ]
      exact mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hq.le)
    have h := norm_sub_norm_le (1 : ℂ) (-((-q) ^ (n + 1)))
    simp only [sub_neg_eq_add, norm_one, norm_neg, norm_pow] at h
    linarith
  have hmajor : Summable (fun n : ℕ => ‖q‖ ^ n / (1 - ‖q‖)) := by
    simpa only [div_eq_mul_inv] using
      (summable_geometric_of_lt_one (norm_nonneg q) hq).mul_right (1 - ‖q‖)⁻¹
  refine ⟨hmajor.of_norm_bounded ?_, ?_, ?_⟩
  · intro n
    have hchar : ‖(ch18Legendre 3 (n + 1) : ℂ)‖ ≤ 1 := by
      rw [hleg]
      unfold RNotes.PartI.Chapter18.chi3
      split_ifs <;> norm_num
    have hnum : ‖(ch18Legendre 3 (n + 1) : ℂ)‖ * ‖q‖ ^ (n + 1) ≤ ‖q‖ ^ n := by
      calc
        _ ≤ ‖q‖ ^ (n + 1) := mul_le_of_le_one_left (by positivity) hchar
        _ ≤ _ := pow_le_pow_of_le_one (norm_nonneg q) hq.le (by omega)
    rw [norm_div, norm_mul, norm_pow]
    calc
      _ ≤ (‖(ch18Legendre 3 (n + 1) : ℂ)‖ * ‖q‖ ^ (n + 1)) / (1 - ‖q‖) :=
        div_le_div_of_nonneg_left (by positivity) hpos (hden n)
      _ ≤ _ := div_le_div_of_nonneg_right hnum hpos.le
  · intro n
    exact norm_pos_iff.mp (hpos.trans_le (hden n))
  · rw [hphi q, hphi (q ^ 3)]
    simp only [hleg]
    exact RNotes.PartI.Chapter18.Entry_18_2_24.entry_18_2_24 q hq
