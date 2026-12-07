-- Prove2me | solution 1 for RamanujanLostNotebook.PartI.entry_18_2_10
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-06T17:02:32.418302+00:00
-- url     : https://prove2.me/submissions/bebf942e-1013-4fb9-a9bd-356a6352a65e

import Definitions.hex_17.hex_1e.Def_RamanujanLostNotebook_PartI_ch18_ch18CubicTheta
import Definitions.hex_bd.hex_d3.Def_RamanujanLostNotebook_PartI_ch18_ch18Legendre
import Definitions.hex_26.hex_75.Def_RNotes_PartI_Chapter18_Entry_18_2_10
import Mathlib

/-!
# Prove2Me node `RamanujanLostNotebook.PartI.entry_18_2_10`

Title: Cubic theta cube.
Source: G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 18, Entry 18.2.10, p. 402, eq. (18.2.9); manuscript (1.83), (3.33).
Follows from: `RNotes.PartI.Chapter18.Entry_18_2_10.entry_18_2_10`. Theorem entry_18_2_10 (q : ℂ) proves the statement def `RNotes.PartI.Chapter18.entry10` of Statements.lean, which is the same identity for every complex q with ‖q‖ < 1 (statements compared; the module has no sorry). Confidence: high.
Difference: extra conjuncts. The node also asserts Summable s1, Summable s2 and that every denominator 1 - q ^ (n+1) and 1 + q ^ (n+1) + q ^ (2(n+1)) is nonzero (the second needs 1 + x + x ^ 2 = (1 - x ^ 3) / (1 - x), or a direct bound, for ‖x‖ < 1); rnote's statement asserts only the identity, written with tsum. rnote has only private summability helpers in the module, so these conjuncts must be proved separately (denominators: ‖q ^ k‖ < 1 for k ≥ 1).
Difference: none in the domain (rnote's printedDomain q is ‖q‖ < 1).
Difference: definitions. ch18CubicTheta q = ∑' v : ℤ × ℤ, q ^ (v.1 ^ 2 + v.1 * v.2 + v.2 ^ 2).toNat (natural exponent); rnote's cubicA q is the same sum with a zpow of the integer form; termwise equal because the form is nonnegative (unchecked in Lean).
Difference: definitions. ch18Legendre 3 n (residue test by squares mod 3) vs rnote's chi3 n (explicit residue table); they agree for every n by a finite check on n % 3 (unchecked in Lean).
-/
namespace RamanujanLostNotebook.PartI
private lemma legendre3_eq_chi3_18210 (n : ℕ) :
    ch18Legendre 3 n = RNotes.PartI.Chapter18.chi3 n := by
  classical
  have h1 : ∃ k ∈ Finset.range 3, k ^ 2 % 3 = 1 :=
    ⟨1, by decide, by decide⟩
  have h2 : ¬ ∃ k ∈ Finset.range 3, k ^ 2 % 3 = 2 := by
    rintro ⟨k, hk, he⟩
    have hk' := Finset.mem_range.mp hk
    interval_cases k <;> norm_num at he
  have hn : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 := by omega
  rcases hn with hn | hn | hn
  · simp [ch18Legendre, RNotes.PartI.Chapter18.chi3, hn]
  · simp [ch18Legendre, RNotes.PartI.Chapter18.chi3, hn, h1]
    simpa only [Finset.mem_range] using h1
  · simp [ch18Legendre, RNotes.PartI.Chapter18.chi3, hn, h2]
    intro k hk he
    exact h2 ⟨k, Finset.mem_range.mpr hk, he⟩

private lemma cubic_eq_18210 (q : ℂ) :
    ch18CubicTheta q = RNotes.PartI.Chapter18.cubicA q := by
  unfold ch18CubicTheta RNotes.PartI.Chapter18.cubicA
  apply tsum_congr
  intro v
  let t : ℤ := v.1 ^ 2 + v.1 * v.2 + v.2 ^ 2
  have ht : 0 ≤ t := by
    dsimp only [t]
    nlinarith only [sq_nonneg (v.1 + v.2), sq_nonneg v.1, sq_nonneg v.2]
  change q ^ t.toNat = q ^ t
  calc
    _ = q ^ (t.toNat : ℤ) := (zpow_natCast q t.toNat).symm
    _ = _ := by rw [Int.toNat_of_nonneg ht]

private lemma disk_pow_18210 (q : ℂ) (hq : ‖q‖ < 1) (n : ℕ) :
    ‖q ^ (n+1)‖ < 1 := by
  rw [norm_pow]
  exact pow_lt_one₀ (norm_nonneg q) hq (by omega)

private lemma den_lower_18210 (Q : ℂ) (hQ : ‖Q‖ < 1) (n : ℕ) :
    1-‖Q‖ ≤ ‖1-Q^(n+1)‖ := by
  have hpow : ‖Q‖^(n+1) ≤ ‖Q‖ := by
    rw [pow_succ]
    exact mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hQ.le)
  have h := norm_sub_norm_le (1:ℂ) (Q^(n+1))
  rw [norm_one, norm_pow] at h
  linarith

private lemma den_ne_18210 (Q : ℂ) (hQ : ‖Q‖ < 1) (n : ℕ) :
    1-Q^(n+1) ≠ 0 :=
  norm_pos_iff.mp ((sub_pos.mpr hQ).trans_le (den_lower_18210 Q hQ n))

private lemma cyclo_ne_18210 (q : ℂ) (hq : ‖q‖ < 1) (n : ℕ) :
    1+q^(n+1)+q^(2*(n+1)) ≠ 0 := by
  have hq3 : ‖q^3‖ < 1 := by
    simpa using disk_pow_18210 q hq 2
  have hn := den_ne_18210 (q^3) hq3 n
  intro hz
  apply hn
  have he : (1-q^(n+1))*(1+q^(n+1)+q^(2*(n+1))) =
      1-(q^3)^(n+1) := by
    rw [pow_mul q 2 (n+1), show (q^2)^(n+1) = (q^(n+1))^2 by
      rw [← pow_mul, ← pow_mul, Nat.mul_comm],
      show (q^3)^(n+1) = (q^(n+1))^3 by
        rw [← pow_mul, ← pow_mul, Nat.mul_comm]]
    ring
  rw [hz, mul_zero] at he
  exact he.symm

private lemma major_18210 (Q z : ℂ) (hQ : ‖Q‖ < 1) (hz : ‖z‖ < 1) :
    Summable (fun n : ℕ => ((n+1 : ℕ) : ℝ)^2*‖z‖^(n+1)/(1-‖Q‖)) := by
  have hg : Summable (fun n : ℕ => (n : ℝ)^2*‖z‖^n) :=
    summable_pow_mul_geometric_of_norm_lt_one 2
      (by simpa [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg z)] using hz)
  have hs := hg.comp_injective (show Function.Injective (fun n : ℕ => n+1) from
    fun _ _ h => Nat.add_right_cancel h)
  simpa only [Function.comp_def, div_eq_mul_inv] using
    hs.mul_right (1-‖Q‖)⁻¹

private lemma weighted_summable_18210 (Q z : ℂ) (hQ : ‖Q‖ < 1) (hz : ‖z‖ < 1)
    (c : ℕ → ℂ) (hc : ∀ n, ‖c n‖ ≤ 1) :
    Summable (fun n : ℕ => c n * ((n+1 : ℕ) : ℂ)^2*z^(n+1)/(1-Q^(n+1))) := by
  apply (major_18210 Q z hQ hz).of_norm_bounded
  intro n
  rw [norm_div, norm_mul, norm_mul, norm_pow, norm_pow, Complex.norm_natCast]
  calc
    _ ≤ (1 * ((n+1 : ℕ) : ℝ)^2 * ‖z‖^(n+1))/‖1-Q^(n+1)‖ := by
      apply div_le_div_of_nonneg_right _ (norm_nonneg _)
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (hc n) (by positivity)) (by positivity)
    _ ≤ _ := by
      rw [one_mul]
      exact div_le_div_of_nonneg_left (by positivity) (sub_pos.mpr hQ)
        (den_lower_18210 Q hQ n)

end RamanujanLostNotebook.PartI

open RamanujanLostNotebook.PartI
theorem solution (q : ℂ) (hq : ‖q‖ < 1) :
    let s1 : ℕ → ℂ := fun n => (ch18Legendre 3 (n + 1) : ℂ) * ((n + 1 : ℕ) : ℂ) ^ 2 * q ^ (n + 1) / (1 - q ^ (n + 1))
    let s2 : ℕ → ℂ := fun n => ((n + 1 : ℕ) : ℂ) ^ 2 * q ^ (n + 1) / (1 + q ^ (n + 1) + q ^ (2 * (n + 1)))
    Summable s1 ∧
      Summable s2 ∧
      (∀ n : ℕ, (1 - q ^ (n + 1)) ≠ 0) ∧
      (∀ n : ℕ, (1 + q ^ (n + 1) + q ^ (2 * (n + 1))) ≠ 0) ∧
      ch18CubicTheta q ^ 3 = 1 - 9 * (∑' n : ℕ, s1 n) + 27 * (∑' n : ℕ, s2 n) := by
  dsimp only
  have hc (n : ℕ) : ‖(ch18Legendre 3 (n+1) : ℂ)‖ ≤ 1 := by
    rw [legendre3_eq_chi3_18210]
    unfold RNotes.PartI.Chapter18.chi3
    split_ifs <;> norm_num
  have hq2 : ‖q^2‖ < 1 := by simpa using disk_pow_18210 q hq 1
  have hq3 : ‖q^3‖ < 1 := by simpa using disk_pow_18210 q hq 2
  have h1 := weighted_summable_18210 q q hq hq
    (fun n => (ch18Legendre 3 (n+1) : ℂ)) hc
  have hA := weighted_summable_18210 (q^3) q hq3 hq
    (fun _ => (1:ℂ)) (by intro n; simp)
  have hB := weighted_summable_18210 (q^3) (q^2) hq3 hq2
    (fun _ => (1:ℂ)) (by intro n; simp)
  simp only [one_mul] at hA hB
  have h2 : Summable (fun n : ℕ => ((n+1 : ℕ) : ℂ)^2*q^(n+1)/
      (1+q^(n+1)+q^(2*(n+1)))) := by
    apply (hA.sub hB).congr
    intro n
    have hden := den_ne_18210 (q^3) hq3 n
    have hcyclo := cyclo_ne_18210 q hq n
    have he2 : (q^2)^(n+1) = (q^(n+1))^2 := by
      rw [← pow_mul, ← pow_mul, Nat.mul_comm]
    have he3 : (q^3)^(n+1) = (q^(n+1))^3 := by
      rw [← pow_mul, ← pow_mul, Nat.mul_comm]
    have he2' : q^(2*(n+1)) = (q^(n+1))^2 := by
      rw [← pow_mul, Nat.mul_comm]
    rw [he3] at hden
    rw [he2'] at hcyclo
    rw [he2, he3, he2']
    field_simp [hden, hcyclo] <;> ring
  refine ⟨h1,h2,den_ne_18210 q hq,cyclo_ne_18210 q hq,?_⟩
  rw [cubic_eq_18210]
  simp only [legendre3_eq_chi3_18210]
  have h := RNotes.PartI.Chapter18.Entry_18_2_10.entry_18_2_10 q
  unfold RNotes.PartI.Chapter18.entry10 at h
  have he := h hq
  simpa only [Nat.cast_pow, Nat.cast_add, Nat.cast_one] using he
