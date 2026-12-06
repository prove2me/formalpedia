-- Prove2me | solution 1 for RamanujanLostNotebook.PartI.entry_9_2_3
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-05T07:57:21.16721+00:00
-- url     : https://prove2.me/submissions/c6f76979-83c9-4463-af75-672ca8728cc1

import Definitions.hex_19.hex_2f.Def_RamanujanLostNotebook_PartI_ch09_ch09Phi
import Definitions.hex_a6.hex_e0.Def_RamanujanLostNotebook_PartI_ch09_ch09PhiTerm
import Definitions.hex_07.hex_a4.Def_RamanujanLostNotebook_PartI_shared_qPoch
import Definitions.hex_c6.hex_d6.Def_RNotes_PartI_Chapter09_Entry_9_2_3
import Definitions.hex_c3.hex_68.Def_RNotes_Foundation_FiniteQPochhammer
import Mathlib

/-!
# Prove2Me node `RamanujanLostNotebook.PartI.entry_9_2_3`

Title: Shifted quadratic transformation.
Source: G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 9, Entry 9.2.3, p. 225, eq. (9.2.5).
Follows from: `RNotes.PartI.Chapter09.Entry_9_2_3.identity` (hypotheses `‖q‖ < 1`, `DenominatorAdmissible b q`, `b ≠ 0`), conclusion `RNotes.PartI.Chapter09.Entry_9_2_3.literalStatement a b q`, i.e. `phi b q a = 1 + ∑' n, literalTerm a b q (n + 1)`.
Difference: rnote's summand `literalTerm a b q m` is indexed from `m = 1` with `(-aq/b;q)_{m-1}`, `b ^ (m - 1)`, `q ^ (m * (3 * m - 1) / 2)`, `1 + a * q ^ (2 * m)`; the stub writes `m = n + 1` directly, so natural subtractions must be simplified (`n + 1 - 1 = n`, `3 * (n + 1) - 1 = 3 * n + 2`).
Difference: rnote's hypothesis order is (hq, hden, hb); the stub's is (hq, hb, hden).
Difference: the stub adds Summable of `ch09PhiTerm q b a` (use `RNotes.PartI.Chapter09.Entry_9_2_1.phiTerm_summable`) and Summable of the shifted right summand, which rnote does not export; it follows from `RNotes.PartI.Chapter09.Entry_9_2_3.uTerm_summable` since the summand equals `uTerm n * (a * q ^ (2 * n + 1)) + uTerm (n + 1)` (see `literalTerm_eq`, which needs `DenominatorAdmissible` and `b ≠ 0`).
Difference: rnote `phi`/`phiTerm` take (b, q, a); platform `ch09Phi`/`ch09PhiTerm` take (q, b, a).
Difference: platform `qPoch a q n` is `∏ k ∈ Finset.range n, (1 - a * q ^ k)`; rnote uses `RNotes.Upstream.finiteQPoch` (an alias of the external q-series package's `qPoch`, whose source was not read); they agree by induction on `n` using `RNotes.Upstream.finiteQPoch_zero` and `RNotes.Upstream.finiteQPoch_succ` (same value 1 at 0 and same factor `1 - a * q ^ n`).
-/
namespace RamanujanLostNotebook.PartI
end RamanujanLostNotebook.PartI

open RamanujanLostNotebook.PartI
theorem solution (q : ℂ) (a b : ℂ) (hq : ‖q‖ < 1) (hb : b ≠ 0)
    (hden : ∀ n : ℕ, qPoch (b * q) q n ≠ 0) :
    Summable (ch09PhiTerm q b a) ∧
    Summable (fun n : ℕ => ((((((qPoch (((-a) * q) / b) q n) * (a ^ (n + 1))) * (b ^ n)) * (q ^ (((n + 1) * ((3 * n) + 2)) / 2))) * (1 + (a * (q ^ ((2 * n) + 2))))) / (qPoch (b * q) q (n + 1)))) ∧
    (ch09Phi q b a) = (1 + (∑' n : ℕ, ((((((qPoch (((-a) * q) / b) q n) * (a ^ (n + 1))) * (b ^ n)) * (q ^ (((n + 1) * ((3 * n) + 2)) / 2))) * (1 + (a * (q ^ ((2 * n) + 2))))) / (qPoch (b * q) q (n + 1))))) := by
  have hp (z t : ℂ) (n : ℕ) :
      qPoch z t n = RNotes.Upstream.finiteQPoch z t n :=
    (RNotes.finiteQPoch_eq_prod_range z t n).symm
  have hterm (z : ℂ) :
      ch09PhiTerm q b z = RNotes.PartI.Chapter09.Entry_9_2_1.phiTerm b q z := by
    funext n
    unfold ch09PhiTerm RNotes.PartI.Chapter09.Entry_9_2_1.phiTerm
    rw [hp]
  have hphi (z : ℂ) :
      ch09Phi q b z = RNotes.PartI.Chapter09.Entry_9_2_1.phi b q z := by
    unfold ch09Phi RNotes.PartI.Chapter09.Entry_9_2_1.phi
    exact tsum_congr (fun n => congrFun (hterm z) n)
  have hq' : RNotes.PartI.Chapter09.Entry_9_2_1.printedDomain q := hq
  have hd' : RNotes.PartI.Chapter09.Entry_9_2_1.DenominatorAdmissible b q := by
    intro n
    rw [← hp (b * q) q n]
    exact hden n

  let f : ℕ → ℂ := fun n =>
    qPoch (-a * q / b) q n * a ^ (n + 1) * b ^ n *
      q ^ ((n + 1) * (3 * n + 2) / 2) *
      (1 + a * q ^ (2 * n + 2)) / qPoch (b * q) q (n + 1)
  have hf : f = fun n : ℕ =>
      RNotes.PartI.Chapter09.Entry_9_2_3.literalTerm a b q (n + 1) := by
    funext n
    have h1 : 3 * (n + 1) - 1 = 3 * n + 2 := by omega
    have h2 : 2 * (n + 1) = 2 * n + 2 := by omega
    simp only [f, RNotes.PartI.Chapter09.Entry_9_2_3.literalTerm,
      ← hp, Nat.add_sub_cancel, h1, h2]

  let U : ℕ → ℂ := RNotes.PartI.Chapter09.Entry_9_2_3.uTerm a b q
  have hU : Summable U :=
    RNotes.PartI.Chapter09.Entry_9_2_3.uTerm_summable a b q hq'
  have hUq : Summable (fun n : ℕ => U n * (a * q ^ (2 * n + 1))) := by
    refine Summable.of_norm_bounded_eventually
      (g := fun n => ‖U n‖ * (‖a‖ * ‖q‖)) (hU.norm.mul_right _) ?_
    refine Filter.Eventually.of_forall fun n => ?_
    rw [norm_mul, norm_mul, norm_pow]
    have hq1 : ‖q‖ ^ (2 * n + 1) ≤ ‖q‖ := by
      rw [pow_succ]
      exact mul_le_of_le_one_left (norm_nonneg _)
        (pow_le_one₀ (norm_nonneg _) hq.le)
    show ‖U n‖ * (‖a‖ * ‖q‖ ^ (2 * n + 1)) ≤
      ‖U n‖ * (‖a‖ * ‖q‖)
    gcongr
  have hU1 : Summable (fun n : ℕ => U (n + 1)) :=
    (summable_nat_add_iff 1).mpr hU
  have hsplit (n : ℕ) :
      RNotes.PartI.Chapter09.Entry_9_2_3.literalTerm a b q (n + 1) =
        U n * (a * q ^ (2 * n + 1)) + U (n + 1) :=
    RNotes.PartI.Chapter09.Entry_9_2_3.literalTerm_eq a b q hd' hb n
  have hLit : Summable (fun n : ℕ =>
      RNotes.PartI.Chapter09.Entry_9_2_3.literalTerm a b q (n + 1)) := by
    simpa only [hsplit] using hUq.add hU1
  change Summable (ch09PhiTerm q b a) ∧ Summable f ∧
    ch09Phi q b a = 1 + (∑' n : ℕ, f n)
  rw [hterm a, hf, hphi a]
  exact ⟨RNotes.PartI.Chapter09.Entry_9_2_1.phiTerm_summable b q a hq',
    hLit, RNotes.PartI.Chapter09.Entry_9_2_3.identity a b q hq' hd' hb⟩
