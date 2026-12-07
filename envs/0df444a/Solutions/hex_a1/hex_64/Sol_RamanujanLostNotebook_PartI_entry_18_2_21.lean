-- Prove2me | solution 1 for RamanujanLostNotebook.PartI.entry_18_2_21
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-06T17:08:37.686275+00:00
-- url     : https://prove2.me/submissions/e456dee8-82f9-4361-86ac-bb439fc467a2

import Definitions.hex_bd.hex_d3.Def_RamanujanLostNotebook_PartI_ch18_ch18Legendre
import Definitions.hex_84.hex_1c.Def_RamanujanLostNotebook_PartI_shared_eulerF
import Definitions.hex_c6.hex_5f.Def_RamanujanLostNotebook_PartI_shared_qPochInf
import Definitions.hex_e0.hex_ae.Def_RNotes_PartI_Chapter18_Entry_18_2_21
import Mathlib

/-!
# Prove2Me node `RamanujanLostNotebook.PartI.entry_18_2_21`

Title: Companion cubic Euler quotient.
Source: G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 18, Entry 18.2.21, p. 406, eq. (1.42); (3.72).
Follows from: `RNotes.PartI.Chapter18.Entry_18_2_21.entry_18_2_21`. Theorem entry_18_2_21 (q : ℂ) proves the statement def `RNotes.PartI.Chapter18.entry21` of Statements.lean, which is the same identity for every complex q with ‖q‖ < 1 (statements compared; the module has no sorry). Confidence: high.
Difference: extra conjuncts. The node also asserts Summable s1, Summable s2 and that every denominator 1 - q ^ (n+1) and 1 - q ^ (3(n+1)) is nonzero; rnote's statement asserts only the identity, written with tsum. rnote has only private summability helpers in the module, so these conjuncts must be proved separately (denominators: ‖q ^ k‖ < 1 for k ≥ 1).
Difference: extra conjunct eulerF (q ^ 3) ≠ 0; the public theorem `RNotes.eulerPochhammerInfinity_ne_zero` (module RNotes.Foundation.FiniteAnalyticQPochhammer) gives it after unfolding.
Difference: extra conjuncts Multipliable (fun n => 1 - (q ^ 9) ^ (n+1)) and the same for q ^ 3; not exported by rnote, standard from summability of ‖q‖ ^ (n+1).
Difference: none in the domain (rnote's printedDomain q is ‖q‖ < 1).
Difference: definitions. eulerF q = qPochInf q q = ∏' k, (1 - q * q ^ k) and rnote's fMinus q = qPochhammerInfinity q q = ∏' n, qPochhammerFactor q q n = ∏' n, (1 - q * q ^ n): the same product after unfolding.
Difference: definitions. ch18Legendre 3 n (residue test by squares mod 3) vs rnote's chi3 n (explicit residue table); they agree for every n by a finite check on n % 3 (unchecked in Lean).
-/
namespace RamanujanLostNotebook.PartI

private theorem entry18_2_21_legendre (n : ℕ) :
    ch18Legendre 3 n = RNotes.PartI.Chapter18.chi3 n := by
  classical
  have hsq (r : ℕ) :
      (∃ k ∈ Finset.range 3, k ^ 2 % 3 = r) ↔ r = 0 ∨ r = 1 := by
    constructor
    · rintro ⟨k, hk, he⟩
      have hk' : k < 3 := Finset.mem_range.mp hk
      interval_cases k <;> norm_num at he ⊢ <;> omega
    · rintro (rfl | rfl)
      · exact ⟨0, by decide, by decide⟩
      · exact ⟨1, by decide, by decide⟩
  have hlt : n % 3 < 3 := Nat.mod_lt _ (by decide)
  have hcases : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 := by omega
  simp only [ch18Legendre, RNotes.PartI.Chapter18.chi3, hsq]
  rcases hcases with h | h | h <;> simp [h]

private theorem entry18_2_21_euler (q : ℂ) :
    eulerF q = RNotes.PartI.Chapter18.fMinus q := rfl

private theorem entry18_2_21_pow_disk (q : ℂ) (hq : ‖q‖ < 1)
    (k : ℕ) (hk : k ≠ 0) : ‖q ^ k‖ < 1 := by
  rw [norm_pow]
  exact pow_lt_one₀ (norm_nonneg q) hq hk

private theorem entry18_2_21_den (q : ℂ) (hq : ‖q‖ < 1)
    (k : ℕ) (hk : k ≠ 0) : (1 - q ^ k) ≠ 0 := by
  intro h
  have hp := entry18_2_21_pow_disk q hq k hk
  have he : q ^ k = 1 := (sub_eq_zero.mp h).symm
  rw [he, norm_one] at hp
  exact (lt_irrefl 1) hp

private theorem entry18_2_21_weighted (r : ℂ) (hr : ‖r‖ < 1) :
    Summable (fun n : ℕ =>
      (RNotes.PartI.Chapter18.chi3 (n + 1) : ℂ) * r ^ (n + 1) /
        (1 - r ^ (n + 1))) := by
  have hL : Summable (fun k : ℕ => r ^ k / (1 - r ^ k)) := by
    simpa using
      (summable_norm_pow_mul_geometric_div_one_sub (𝕜 := ℂ) 0 (r := r) hr)
  have hs : Summable (fun n : ℕ => r ^ (n + 1) / (1 - r ^ (n + 1))) :=
    hL.comp_injective (by
      intro i j hij
      change i + 1 = j + 1 at hij
      omega)
  have hchi (n : ℕ) : ‖(RNotes.PartI.Chapter18.chi3 n : ℂ)‖ ≤ 1 := by
    unfold RNotes.PartI.Chapter18.chi3
    split_ifs <;> norm_num
  apply hs.norm.of_norm_bounded
  intro n
  rw [mul_div_assoc, norm_mul]
  calc
    _ ≤ 1 * ‖r ^ (n + 1) / (1 - r ^ (n + 1))‖ :=
      mul_le_mul_of_nonneg_right (hchi (n + 1)) (norm_nonneg _)
    _ = _ := one_mul _

private theorem entry18_2_21_multipliable (r : ℂ) (hr : ‖r‖ < 1) :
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
    let s1 : ℕ → ℂ := fun n => (ch18Legendre 3 (n + 1) : ℂ) * q ^ (n + 1) / (1 - q ^ (n + 1))
    let s2 : ℕ → ℂ := fun n => (ch18Legendre 3 (n + 1) : ℂ) * q ^ (3 * (n + 1)) / (1 - q ^ (3 * (n + 1)))
    Summable s1 ∧
      Summable s2 ∧
      (∀ n : ℕ, (1 - q ^ (n + 1)) ≠ 0) ∧
      (∀ n : ℕ, (1 - q ^ (3 * (n + 1))) ≠ 0) ∧
      eulerF (q ^ 3) ≠ 0 ∧
      Multipliable (fun n : ℕ => (1 : ℂ) - (q ^ 9) ^ (n + 1)) ∧
      Multipliable (fun n : ℕ => (1 : ℂ) - (q ^ 3) ^ (n + 1)) ∧
      q * eulerF (q ^ 9) ^ 3 / eulerF (q ^ 3) = (∑' n : ℕ, s1 n) - (∑' n : ℕ, s2 n) := by
  dsimp only
  simp only [entry18_2_21_legendre, entry18_2_21_euler]
  have hq3 : ‖q ^ 3‖ < 1 :=
    entry18_2_21_pow_disk q hq 3 (by decide)
  have hq9 : ‖q ^ 9‖ < 1 :=
    entry18_2_21_pow_disk q hq 9 (by decide)
  have hs3 : Summable (fun n : ℕ =>
      (RNotes.PartI.Chapter18.chi3 (n + 1) : ℂ) * q ^ (3 * (n + 1)) /
        (1 - q ^ (3 * (n + 1)))) := by
    simpa only [← pow_mul] using entry18_2_21_weighted (q ^ 3) hq3
  have hEuler : RNotes.PartI.Chapter18.fMinus (q ^ 3) ≠ 0 :=
    RNotes.eulerPochhammerInfinity_ne_zero (q ^ 3) hq3
  refine ⟨entry18_2_21_weighted q hq, hs3, ?_, ?_, hEuler,
    entry18_2_21_multipliable (q ^ 9) hq9,
    entry18_2_21_multipliable (q ^ 3) hq3, ?_⟩
  · intro n
    exact entry18_2_21_den q hq (n + 1) (by omega)
  · intro n
    exact entry18_2_21_den q hq (3 * (n + 1)) (by omega)
  · exact RNotes.PartI.Chapter18.Entry_18_2_21.entry_18_2_21 q hq
