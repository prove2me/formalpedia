-- Prove2me | solution 1 for RamanujanLostNotebook.PartI.entry_18_2_22
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-05T20:41:48.072039+00:00
-- url     : https://prove2.me/submissions/2d74a47a-07d7-483f-9473-006991450088

import Definitions.hex_bd.hex_d3.Def_RamanujanLostNotebook_PartI_ch18_ch18Legendre
import Definitions.hex_84.hex_1c.Def_RamanujanLostNotebook_PartI_shared_eulerF
import Definitions.hex_c6.hex_5f.Def_RamanujanLostNotebook_PartI_shared_qPochInf
import Definitions.hex_66.hex_5e.Def_RNotes_PartI_Chapter18_Entry_18_2_22
import Mathlib

/-!
# Prove2Me node `RamanujanLostNotebook.PartI.entry_18_2_22`

Title: Quintic Euler quotient.
Source: G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 18, Entry 18.2.22, p. 406, eq. (1.51); (3.81).
Follows from: theorem `RNotes.PartI.Chapter18.Entry_18_2_22.entry_18_2_22` (module `RNotes.PartI.Chapter18.Entry_18_2_22`), which proves statement `RNotes.PartI.Chapter18.entry22` of `RNotes.PartI.Chapter18.Statements` for every complex q.
Difference: extra conjuncts. The node also asserts Summable s1 and that every denominator is nonzero; rnote's statement asserts only the identity, written with tsum. rnote has only private summability helpers in the module, so these conjuncts must be proved separately (denominators: ‖q ^ k‖ < 1 for k ≥ 1).
Difference: extra conjunct eulerF (q ^ 5) ≠ 0; the public theorem `RNotes.eulerPochhammerInfinity_ne_zero` (module RNotes.Foundation.FiniteAnalyticQPochhammer) gives it after unfolding.
Difference: extra conjuncts Multipliable (fun n => 1 - q ^ (n+1)) and the same for q ^ 5; not exported by rnote, standard from summability of ‖q‖ ^ (n+1).
Difference: none in the domain (rnote's printedDomain q is ‖q‖ < 1).
Difference: definitions. eulerF q = qPochInf q q = ∏' k, (1 - q * q ^ k) and rnote's fMinus q = qPochhammerInfinity q q = ∏' n, qPochhammerFactor q q n = ∏' n, (1 - q * q ^ n): the same product after unfolding.
Difference: definitions. ch18Legendre 5 n (residue test by squares mod 5) vs rnote's chi5 n (explicit residue table); they agree for every n by a finite check on n % 5 (unchecked in Lean).
-/
namespace RamanujanLostNotebook.PartI

private theorem entry18_2_22_legendre (n : ℕ) :
    ch18Legendre 5 n = RNotes.PartI.Chapter18.chi5 n := by
  classical
  have hsq (r : ℕ) :
      (∃ k ∈ Finset.range 5, k ^ 2 % 5 = r) ↔
        r = 0 ∨ r = 1 ∨ r = 4 := by
    constructor
    · rintro ⟨k, hk, he⟩
      have hk' : k < 5 := Finset.mem_range.mp hk
      interval_cases k <;> norm_num at he ⊢ <;> omega
    · rintro (rfl | rfl | rfl)
      · exact ⟨0, by decide, by decide⟩
      · exact ⟨1, by decide, by decide⟩
      · exact ⟨2, by decide, by decide⟩
  have hlt : n % 5 < 5 := Nat.mod_lt _ (by decide)
  have hcases : n % 5 = 0 ∨ n % 5 = 1 ∨ n % 5 = 2 ∨
      n % 5 = 3 ∨ n % 5 = 4 := by omega
  simp only [ch18Legendre, RNotes.PartI.Chapter18.chi5, hsq]
  rcases hcases with h | h | h | h | h <;> simp [h]

private theorem entry18_2_22_euler (q : ℂ) :
    eulerF q = RNotes.PartI.Chapter18.fMinus q := rfl

private theorem entry18_2_22_multipliable (r : ℂ) (hr : ‖r‖ < 1) :
    Multipliable (fun n : ℕ => (1 : ℂ) - r ^ (n + 1)) := by
  have h : HasProd (RNotes.qPochhammerFactor r r)
      (RNotes.qPochhammerInfinity r r) :=
    RNotes.qPochhammer_converges r r hr
  have hm := h.multipliable
  have he : (fun n : ℕ => (1 : ℂ) - r ^ (n + 1)) = RNotes.qPochhammerFactor r r := by
    funext n
    change (1 : ℂ) - r ^ (n + 1) = 1 - r * r ^ n
    rw [pow_succ']
  rw [he]
  exact hm

end RamanujanLostNotebook.PartI

open RamanujanLostNotebook.PartI
theorem solution (q : ℂ) (hq : ‖q‖ < 1) :
    let s1 : ℕ → ℂ := fun n => (ch18Legendre 5 (n + 1) : ℂ) * ((n + 1 : ℕ) : ℂ) * q ^ (n + 1) / (1 - q ^ (n + 1))
    Summable s1 ∧
      (∀ n : ℕ, (1 - q ^ (n + 1)) ≠ 0) ∧
      eulerF (q ^ 5) ≠ 0 ∧
      Multipliable (fun n : ℕ => (1 : ℂ) - (q) ^ (n + 1)) ∧
      Multipliable (fun n : ℕ => (1 : ℂ) - (q ^ 5) ^ (n + 1)) ∧
      eulerF (q) ^ 5 / eulerF (q ^ 5) = 1 - 5 * ∑' n : ℕ, s1 n := by
  dsimp only
  simp only [entry18_2_22_legendre, entry18_2_22_euler]
  have hq5 : ‖q ^ 5‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg q) hq (by decide)
  have hEuler : RNotes.PartI.Chapter18.fMinus (q ^ 5) ≠ 0 := by
    exact RNotes.eulerPochhammerInfinity_ne_zero (q ^ 5) hq5
  refine ⟨?_, ?_, hEuler, entry18_2_22_multipliable q hq,
    entry18_2_22_multipliable (q ^ 5) hq5, ?_⟩
  · have hL : Summable (fun k : ℕ => (k : ℂ) * q ^ k / (1 - q ^ k)) := by
      simpa only [pow_one] using
        (summable_norm_pow_mul_geometric_div_one_sub (𝕜 := ℂ) 1 (r := q) hq)
    have hs : Summable (fun n : ℕ =>
        ((n + 1 : ℕ) : ℂ) * q ^ (n + 1) / (1 - q ^ (n + 1))) :=
      hL.comp_injective (by
        intro i j hij
        change i + 1 = j + 1 at hij
        omega)
    have hchi (n : ℕ) : ‖(RNotes.PartI.Chapter18.chi5 n : ℂ)‖ ≤ 1 := by
      unfold RNotes.PartI.Chapter18.chi5
      split_ifs <;> norm_num
    apply hs.norm.of_norm_bounded
    intro n
    rw [mul_assoc, mul_div_assoc, norm_mul]
    calc
      _ ≤ 1 * ‖((n + 1 : ℕ) : ℂ) * q ^ (n + 1) / (1 - q ^ (n + 1))‖ :=
        mul_le_mul_of_nonneg_right (hchi (n + 1)) (norm_nonneg _)
      _ = _ := one_mul _
  · intro n h
    have hp : ‖q ^ (n + 1)‖ < 1 := by
      rw [norm_pow]
      exact pow_lt_one₀ (norm_nonneg q) hq (by omega)
    have he : q ^ (n + 1) = 1 := (sub_eq_zero.mp h).symm
    rw [he, norm_one] at hp
    exact (lt_irrefl 1) hp
  · exact RNotes.PartI.Chapter18.Entry_18_2_22.entry_18_2_22 q hq
