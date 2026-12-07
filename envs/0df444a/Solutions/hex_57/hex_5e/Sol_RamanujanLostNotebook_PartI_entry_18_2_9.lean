-- Prove2me | solution 1 for RamanujanLostNotebook.PartI.entry_18_2_9
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-06T17:11:47.227559+00:00
-- url     : https://prove2.me/submissions/4152ebdf-8970-4493-82bb-a817c9ec2718

import Definitions.hex_17.hex_1e.Def_RamanujanLostNotebook_PartI_ch18_ch18CubicTheta
import Definitions.hex_4e.hex_e4.Def_RamanujanLostNotebook_PartI_ch18_ch18Principal
import Definitions.hex_51.hex_7a.Def_RNotes_PartI_Chapter18_Entry_18_2_9
import Mathlib

/-!
# Prove2Me node `RamanujanLostNotebook.PartI.entry_18_2_9`

Title: Cubic theta square.
Source: G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 18, Entry 18.2.9, p. 402, eq. (1.82); (3.32).
Follows from: `RNotes.PartI.Chapter18.Entry_18_2_9.entry_18_2_9`. Theorem entry_18_2_9 (q : ℂ) proves the statement def `RNotes.PartI.Chapter18.entry09` of Statements.lean, which is the same identity for every complex q with ‖q‖ < 1 (statements compared; the module has no sorry). Confidence: high.
Difference: extra conjuncts. The node also asserts Summable s1 and that every denominator 1 - q ^ (n+1) is nonzero; rnote's statement asserts only the identity, written with tsum. rnote has only private summability helpers in the module, so these conjuncts must be proved separately (denominators: ‖q ^ k‖ < 1 for k ≥ 1).
Difference: none in the domain (rnote's printedDomain q is ‖q‖ < 1).
Difference: definitions. ch18CubicTheta q = ∑' v : ℤ × ℤ, q ^ (v.1 ^ 2 + v.1 * v.2 + v.2 ^ 2).toNat (natural exponent); rnote's cubicA q is the same sum with a zpow of the integer form; termwise equal because the form is nonnegative (unchecked in Lean).
Difference: definitions. ch18Principal 3 n = if 3 ∣ n then 0 else 1 vs rnote's principal3 n = if n % 3 = 0 then 0 else 1; equal for every n.
-/
namespace RamanujanLostNotebook.PartI

private noncomputable def entry1829Term (Q z : ℂ) (n : ℕ) : ℂ :=
  (RNotes.PartI.Chapter18.principal3 (n+1) : ℂ)*((n+1 : ℕ) : ℂ)*z^(n+1)/(1-Q^(n+1))

private lemma entry1829DenLower (Q : ℂ) (hQ : ‖Q‖ < 1) (n : ℕ) :
    1-‖Q‖ ≤ ‖1-Q^(n+1)‖ := by
  have hp : ‖Q‖^(n+1) ≤ ‖Q‖ := by
    rw [pow_succ]
    exact mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hQ.le)
  have h := norm_sub_norm_le (1:ℂ) (Q^(n+1))
  rw [norm_one,norm_pow] at h
  linarith

private lemma entry1829DenNe (Q : ℂ) (hQ : ‖Q‖ < 1) (n : ℕ) :
    1-Q^(n+1) ≠ 0 :=
  norm_pos_iff.mp ((sub_pos.mpr hQ).trans_le (entry1829DenLower Q hQ n))

private lemma entry1829Summable (Q z : ℂ) (hQ : ‖Q‖ < 1) (hz : ‖z‖ < 1) :
    Summable (entry1829Term Q z) := by
  have hg := (hasSum_choose_mul_geometric_of_norm_lt_one (𝕜 := ℝ) 1
    (r := ‖z‖) (by simpa only [Real.norm_eq_abs,abs_of_nonneg (norm_nonneg z)] using hz)).summable
  have hg' : Summable (fun n : ℕ => ((n+1 : ℕ) : ℝ)*‖z‖^n) := by
    simpa only [Nat.choose_one_right] using hg
  have hm : Summable (fun n : ℕ => ((n+1 : ℕ) : ℝ)*‖z‖^(n+1)/(1-‖Q‖)) := by
    have hh := hg'.mul_right (‖z‖*(1-‖Q‖)⁻¹)
    simpa only [pow_succ,div_eq_mul_inv,mul_assoc] using hh
  apply hm.of_norm_bounded
  intro n
  have hb :
      ‖((n+1 : ℕ) : ℂ)*z^(n+1)/(1-Q^(n+1))‖ ≤
        ((n+1 : ℕ) : ℝ)*‖z‖^(n+1)/(1-‖Q‖) := by
    rw [norm_div,norm_mul,Complex.norm_natCast,norm_pow]
    exact div_le_div_of_nonneg_left (by positivity) (sub_pos.mpr hQ)
      (entry1829DenLower Q hQ n)
  by_cases hn : (n+1)%3=0
  · simp only [entry1829Term,RNotes.PartI.Chapter18.principal3,hn,if_true,Int.cast_zero,zero_mul,zero_div,norm_zero]
    exact div_nonneg
      (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (norm_nonneg z) _))
      (sub_nonneg.mpr hQ.le)
  · simpa only [entry1829Term,RNotes.PartI.Chapter18.principal3,hn,if_false,Int.cast_one,one_mul] using hb

private lemma entry1829Principal (n : ℕ) :
    ch18Principal 3 n = RNotes.PartI.Chapter18.principal3 n := by
  simp only [ch18Principal, RNotes.PartI.Chapter18.principal3, Nat.dvd_iff_mod_eq_zero]

private lemma entry1829Theta (q : ℂ) :
    ch18CubicTheta q = RNotes.PartI.Chapter18.cubicA q := by
  unfold ch18CubicTheta RNotes.PartI.Chapter18.cubicA
  apply tsum_congr
  intro p
  have h : 0 ≤ p.1^2+p.1*p.2+p.2^2 := by
    have hb : p.1^2+p.2^2 ≤ 2*(p.1^2+p.1*p.2+p.2^2) := by
      nlinarith [sq_nonneg (p.1+p.2)]
    nlinarith [sq_nonneg p.1, sq_nonneg p.2]
  rw [← zpow_natCast, Int.toNat_of_nonneg h]

end RamanujanLostNotebook.PartI

open RamanujanLostNotebook.PartI
theorem solution (q : ℂ) (hq : ‖q‖ < 1) :
    let s1 : ℕ → ℂ := fun n => (ch18Principal 3 (n + 1) : ℂ) * ((n + 1 : ℕ) : ℂ) * q ^ (n + 1) / (1 - q ^ (n + 1))
    Summable s1 ∧
      (∀ n : ℕ, (1 - q ^ (n + 1)) ≠ 0) ∧
      ch18CubicTheta q ^ 2 = 1 + 12 * ∑' n : ℕ, s1 n := by
  dsimp only
  refine ⟨?_, entry1829DenNe q hq, ?_⟩
  · simp only [entry1829Principal]
    exact entry1829Summable q q hq hq
  · rw [entry1829Theta q]
    have h := RNotes.PartI.Chapter18.Entry_18_2_9.entry_18_2_9 q
    unfold RNotes.PartI.Chapter18.entry09 at h
    have he := h (show RNotes.PartI.Chapter18.printedDomain q from hq)
    simpa only [entry1829Principal] using he
