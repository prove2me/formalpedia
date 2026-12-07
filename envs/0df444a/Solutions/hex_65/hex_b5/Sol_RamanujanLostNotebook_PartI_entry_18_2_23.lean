-- Prove2me | solution 1 for RamanujanLostNotebook.PartI.entry_18_2_23
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-06T17:08:38.906141+00:00
-- url     : https://prove2.me/submissions/27d3a7da-971a-41fe-a0c3-8805bc9f7f27

import Definitions.hex_bd.hex_d3.Def_RamanujanLostNotebook_PartI_ch18_ch18Legendre
import Definitions.hex_84.hex_1c.Def_RamanujanLostNotebook_PartI_shared_eulerF
import Definitions.hex_c6.hex_5f.Def_RamanujanLostNotebook_PartI_shared_qPochInf
import Definitions.hex_84.hex_ef.Def_RNotes_PartI_Chapter18_Entry_18_2_23
import Mathlib

/-!
# Prove2Me node `RamanujanLostNotebook.PartI.entry_18_2_23`

Title: Companion quintic Euler quotient.
Source: G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 18, Entry 18.2.23, p. 407, eq. (1.52); (3.82).
Follows from: `RNotes.PartI.Chapter18.Entry_18_2_23.entry_18_2_23`. Theorem entry_18_2_23 (q : ℂ) proves the statement def `RNotes.PartI.Chapter18.entry23` of Statements.lean, which is the same identity for every complex q with ‖q‖ < 1 (statements compared; the module has no sorry). Confidence: high.
Difference: extra conjuncts. The node also asserts Summable s1 and that every denominator 1 - q ^ (n+1) is nonzero (the series has (1 - q ^ (n+1)) ^ 2 in the denominator); rnote's statement asserts only the identity, written with tsum. rnote has only private summability helpers in the module, so these conjuncts must be proved separately (denominators: ‖q ^ k‖ < 1 for k ≥ 1).
Difference: extra conjunct eulerF q ≠ 0; the public theorem `RNotes.eulerPochhammerInfinity_ne_zero` (module RNotes.Foundation.FiniteAnalyticQPochhammer) gives it after unfolding.
Difference: extra conjuncts Multipliable (fun n => 1 - q ^ (n+1)) and the same for q ^ 5; not exported by rnote, standard from summability of ‖q‖ ^ (n+1).
Difference: none in the domain (rnote's printedDomain q is ‖q‖ < 1).
Difference: definitions. eulerF q = qPochInf q q = ∏' k, (1 - q * q ^ k) and rnote's fMinus q = qPochhammerInfinity q q = ∏' n, qPochhammerFactor q q n = ∏' n, (1 - q * q ^ n): the same product after unfolding.
Difference: definitions. ch18Legendre 5 n (residue test by squares mod 5) vs rnote's chi5 n (explicit residue table); they agree for every n by a finite check on n % 5 (unchecked in Lean).
-/
namespace RamanujanLostNotebook.PartI

private theorem entry18_2_23_legendre (n : ℕ) :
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

private theorem entry18_2_23_euler (q : ℂ) :
    eulerF q = RNotes.PartI.Chapter18.fMinus q := rfl

private theorem entry18_2_23_multipliable (r : ℂ) (hr : ‖r‖ < 1) :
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
    let s1 : ℕ → ℂ := fun n => (ch18Legendre 5 (n + 1) : ℂ) * q ^ (n + 1) / (1 - q ^ (n + 1)) ^ 2
    Summable s1 ∧
      (∀ n : ℕ, (1 - q ^ (n + 1)) ≠ 0) ∧
      eulerF (q) ≠ 0 ∧
      Multipliable (fun n : ℕ => (1 : ℂ) - (q ^ 5) ^ (n + 1)) ∧
      Multipliable (fun n : ℕ => (1 : ℂ) - (q) ^ (n + 1)) ∧
      q * eulerF (q ^ 5) ^ 5 / eulerF (q) = ∑' n : ℕ, s1 n := by
  dsimp only
  simp only [entry18_2_23_legendre, entry18_2_23_euler]
  have hq5 : ‖q ^ 5‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg q) hq (by decide)
  have hden (n : ℕ) : 1 - ‖q‖ ≤ ‖1 - q ^ (n + 1)‖ := by
    have hp : ‖q‖ ^ (n + 1) ≤ ‖q‖ := by
      rw [pow_succ]
      exact mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hq.le)
    have h := norm_sub_norm_le (1 : ℂ) (q ^ (n + 1))
    rw [norm_one, norm_pow] at h
    linarith
  have hEuler : RNotes.PartI.Chapter18.fMinus q ≠ 0 :=
    RNotes.eulerPochhammerInfinity_ne_zero q hq
  refine ⟨?_, ?_, hEuler, entry18_2_23_multipliable (q ^ 5) hq5,
    entry18_2_23_multipliable q hq, ?_⟩
  · have hg := (summable_nat_add_iff 1).mpr
      (summable_geometric_of_lt_one (norm_nonneg q) hq)
    have hb : Summable (fun n : ℕ => ‖q‖ ^ (n + 1) / (1 - ‖q‖) ^ 2) := by
      simpa only [div_eq_mul_inv] using hg.mul_right ((1 - ‖q‖) ^ 2)⁻¹
    have hchi (n : ℕ) : ‖(RNotes.PartI.Chapter18.chi5 n : ℂ)‖ ≤ 1 := by
      unfold RNotes.PartI.Chapter18.chi5
      split_ifs <;> norm_num
    apply hb.of_norm_bounded
    intro n
    have hpos : 0 < 1 - ‖q‖ := sub_pos.mpr hq
    have hd : (1 - ‖q‖) ^ 2 ≤ ‖1 - q ^ (n + 1)‖ ^ 2 :=
      pow_le_pow_left₀ hpos.le (hden n) 2
    rw [norm_div, norm_mul, norm_pow, norm_pow]
    calc
      _ ≤ ‖q‖ ^ (n + 1) / ‖1 - q ^ (n + 1)‖ ^ 2 :=
        div_le_div_of_nonneg_right
          (mul_le_of_le_one_left (by positivity) (hchi (n + 1))) (by positivity)
      _ ≤ _ := div_le_div_of_nonneg_left (by positivity) (by positivity) hd
  · intro n
    exact norm_pos_iff.mp ((sub_pos.mpr hq).trans_le (hden n))
  · exact RNotes.PartI.Chapter18.Entry_18_2_23.entry_18_2_23 q hq
