-- Prove2me | solution 1 for RamanujanLostNotebook.PartI.entry_18_2_13
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-05T20:25:21.625535+00:00
-- url     : https://prove2.me/submissions/b4e5313c-e78b-427f-a77d-4e35bf25811e

import Definitions.hex_bd.hex_d3.Def_RamanujanLostNotebook_PartI_ch18_ch18Legendre
import Definitions.hex_24.hex_2d.Def_RamanujanLostNotebook_PartI_shared_thetaPsi
import Definitions.hex_b3.hex_e7.Def_RNotes_PartI_Chapter18_Entry_18_2_13
import Mathlib

/-!
# Prove2Me node `RamanujanLostNotebook.PartI.entry_18_2_13`

Title: Discriminant-seven product of psi.
Source: G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 18, Entry 18.2.13, p. 404, eq. (1.72).
Follows from: theorem `RNotes.PartI.Chapter18.Entry_18_2_13.entry_18_2_13` (module `RNotes.PartI.Chapter18.Entry_18_2_13`), which proves statement `RNotes.PartI.Chapter18.entry13` of `RNotes.PartI.Chapter18.Statements` for every complex q.
Difference: extra conjuncts. The node also asserts Summable s1 and that every denominator is nonzero; rnote's statement asserts only the identity, written with tsum. rnote has only private summability helpers in the module, so these conjuncts must be proved separately (denominators: ‖q ^ k‖ < 1 for k ≥ 1).
Difference: none in the domain (rnote's printedDomain q is ‖q‖ < 1).
Difference: none for psi (thetaPsi and rnote's psi have the same defining series).
Difference: definitions. ch18Legendre 7 n (residue test by squares mod 7) vs rnote's chi7 n (explicit residue table); they agree for every n by a finite check on n % 7 (unchecked in Lean). Here only odd arguments 2n+1 occur.
-/
namespace RamanujanLostNotebook.PartI
private theorem entry18_2_13_legendre7 (n : ℕ) :
    ch18Legendre 7 n = RNotes.PartI.Chapter18.chi7 n := by
  have hsq (r : ℕ) :
      (∃ k ∈ Finset.range 7, k ^ 2 % 7 = r) ↔
        r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 4 := by
    constructor
    · rintro ⟨k, hk, he⟩
      have hk' : k < 7 := Finset.mem_range.mp hk
      interval_cases k <;> norm_num at he ⊢ <;> omega
    · rintro (rfl | rfl | rfl | rfl)
      · exact ⟨0, by decide, by decide⟩
      · exact ⟨1, by decide, by decide⟩
      · exact ⟨3, by decide, by decide⟩
      · exact ⟨2, by decide, by decide⟩
  have hr : n % 7 < 7 := Nat.mod_lt _ (by decide)
  by_cases h0 : n % 7 = 0
  · norm_num [ch18Legendre, RNotes.PartI.Chapter18.chi7, h0]
  · by_cases hp : n % 7 = 1 ∨ n % 7 = 2 ∨ n % 7 = 4
    · have he : ∃ k ∈ Finset.range 7, k ^ 2 % 7 = n % 7 :=
        (hsq _).2 (Or.inr hp)
      simp only [ch18Legendre, RNotes.PartI.Chapter18.chi7, h0, hp, he,
        if_false, if_true]
    · have he : ¬ (∃ k ∈ Finset.range 7, k ^ 2 % 7 = n % 7) := by
        intro h
        rcases (hsq _).1 h with h | h
        · exact h0 h
        · exact hp h
      have hn : n % 7 = 3 ∨ n % 7 = 5 ∨ n % 7 = 6 := by omega
      simp only [ch18Legendre, RNotes.PartI.Chapter18.chi7, h0, hp, he, hn,
        if_false, if_true]

end RamanujanLostNotebook.PartI

open RamanujanLostNotebook.PartI
theorem solution (q : ℂ) (hq : ‖q‖ < 1) :
    let s1 : ℕ → ℂ := fun n => (ch18Legendre 7 (2 * n + 1) : ℂ) * q ^ (2 * n + 1) / (1 - q ^ (2 * n + 1))
    Summable s1 ∧
      (∀ n : ℕ, (1 - q ^ (2 * n + 1)) ≠ 0) ∧
      q * thetaPsi (q) * thetaPsi (q ^ 7) = ∑' n : ℕ, s1 n := by
  dsimp only
  simp only [entry18_2_13_legendre7]
  refine ⟨?_, ?_, ?_⟩
  · have hL : Summable (fun k : ℕ => q ^ k / (1 - q ^ k)) := by
      simpa using
        (summable_norm_pow_mul_geometric_div_one_sub (𝕜 := ℂ) 0 (r := q) hq)
    have ho : Summable (fun n : ℕ => q ^ (2 * n + 1) / (1 - q ^ (2 * n + 1))) :=
      hL.comp_injective (by
        intro i j hij
        change 2 * i + 1 = 2 * j + 1 at hij
        omega)
    have hchi (n : ℕ) : ‖(RNotes.PartI.Chapter18.chi7 n : ℂ)‖ ≤ 1 := by
      unfold RNotes.PartI.Chapter18.chi7
      split_ifs <;> norm_num
    apply ho.norm.of_norm_bounded
    intro n
    rw [mul_div_assoc, norm_mul]
    calc
      _ ≤ 1 * ‖q ^ (2 * n + 1) / (1 - q ^ (2 * n + 1))‖ :=
        mul_le_mul_of_nonneg_right (hchi (2 * n + 1)) (norm_nonneg _)
      _ = _ := one_mul _
  · intro n h
    have hp : ‖q ^ (2 * n + 1)‖ < 1 := by
      rw [norm_pow]
      exact pow_lt_one₀ (norm_nonneg q) hq (by omega)
    have he : q ^ (2 * n + 1) = 1 := (sub_eq_zero.mp h).symm
    rw [he, norm_one] at hp
    exact (lt_irrefl 1) hp
  · exact RNotes.PartI.Chapter18.Entry_18_2_13.entry_18_2_13 q hq
