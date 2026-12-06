-- Prove2me | solution 1 for RamanujanLostNotebook.PartI.entry_9_2_2
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-05T07:57:20.336142+00:00
-- url     : https://prove2.me/submissions/635dbea9-ab6d-4574-9872-27de18cedc3c

import Definitions.hex_19.hex_2f.Def_RamanujanLostNotebook_PartI_ch09_ch09Phi
import Definitions.hex_a6.hex_e0.Def_RamanujanLostNotebook_PartI_ch09_ch09PhiTerm
import Definitions.hex_07.hex_a4.Def_RamanujanLostNotebook_PartI_shared_qPoch
import Definitions.hex_78.hex_7b.Def_RNotes_PartI_Chapter09_Entry_9_2_2
import Definitions.hex_c6.hex_d6.Def_RNotes_PartI_Chapter09_Entry_9_2_3
import Mathlib

/-!
# Prove2Me node `RamanujanLostNotebook.PartI.entry_9_2_2`

Title: Quadratic transformation of the distinct-part series.
Source: G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 9, Entry 9.2.2, p. 225, eq. (9.2.4).
Follows from: `RNotes.PartI.Chapter09.Entry_9_2_2.identity` (hypotheses `‖q‖ < 1`, `DenominatorAdmissible b q`, `b ≠ 0`), conclusion `RNotes.PartI.Chapter09.Entry_9_2_2.literalStatement a b q`, i.e. `phi b q a = literalRightSeries a b q`. A denominator-free form valid at `b = 0` is `RNotes.PartI.Chapter09.Entry_9_2_2.homogeneousIdentity`.
Difference: rnote's hypothesis order is (hq, hden, hb); the stub's is (hq, hb, hden).
Difference: the stub adds Summable of `ch09PhiTerm q b a` (use `RNotes.PartI.Chapter09.Entry_9_2_1.phiTerm_summable`) and Summable of the right summand, which rnote does not export; it can be obtained from `RNotes.PartI.Chapter09.Entry_9_2_3.uTerm_summable` (not imported by this stub; `homogeneousRightTerm n = uTerm n * (1 + a * q ^ (2 * n + 1))`, and `homogeneous_eq_literal` converts to the literal summand when `b ≠ 0`), or from the Rogers-Fine endpoint package.
Difference: rnote `phi`/`phiTerm` take (b, q, a); platform `ch09Phi`/`ch09PhiTerm` take (q, b, a).
Difference: platform `qPoch a q n` is `∏ k ∈ Finset.range n, (1 - a * q ^ k)`; rnote uses `RNotes.Upstream.finiteQPoch` (an alias of the external q-series package's `qPoch`, whose source was not read); they agree by induction on `n` using `RNotes.Upstream.finiteQPoch_zero` and `RNotes.Upstream.finiteQPoch_succ` (same value 1 at 0 and same factor `1 - a * q ^ n`).
-/
namespace RamanujanLostNotebook.PartI

private theorem entry922_qPoch (a q : ℂ) (n : ℕ) :
    qPoch a q n = RNotes.Upstream.finiteQPoch a q n := by
  induction n with
  | zero =>
      rw [RNotes.Upstream.finiteQPoch_zero]
      simp [qPoch]
  | succ n ih =>
      have hstep : qPoch a q (n + 1) = qPoch a q n * (1 - a * q ^ n) := by
        simp only [qPoch, Finset.prod_range_succ]
      rw [hstep, ih, RNotes.Upstream.finiteQPoch_succ]

private theorem entry922_right_summable (a b q : ℂ) (hq : ‖q‖ < 1)
    (hb : b ≠ 0) :
    Summable (RNotes.PartI.Chapter09.Entry_9_2_2.literalRightTerm a b q) := by
  let U := RNotes.PartI.Chapter09.Entry_9_2_3.uTerm a b q
  have hU : Summable U :=
    RNotes.PartI.Chapter09.Entry_9_2_3.uTerm_summable a b q hq
  have hUq : Summable (fun n : ℕ => U n * (a * q ^ (2 * n + 1))) := by
    refine Summable.of_norm_bounded_eventually
      (g := fun n => ‖U n‖ * (‖a‖ * ‖q‖)) (hU.norm.mul_right _) ?_
    refine Filter.Eventually.of_forall fun n => ?_
    rw [norm_mul, norm_mul, norm_pow]
    have hq1 : ‖q‖ ^ (2 * n + 1) ≤ ‖q‖ := by
      rw [pow_succ]
      exact mul_le_of_le_one_left (norm_nonneg _)
        (pow_le_one₀ (norm_nonneg _) hq.le)
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hq1 (norm_nonneg a)) (norm_nonneg (U n))
  have he : RNotes.PartI.Chapter09.Entry_9_2_2.homogeneousRightTerm a b q =
      (fun n : ℕ => U n + U n * (a * q ^ (2 * n + 1))) := by
    funext n
    exact RNotes.PartI.Chapter09.Entry_9_2_3.homogeneousRightTerm_eq a b q n
  have hH : Summable (RNotes.PartI.Chapter09.Entry_9_2_2.homogeneousRightTerm a b q) := by
    rw [he]
    exact hU.add hUq
  have he' : RNotes.PartI.Chapter09.Entry_9_2_2.homogeneousRightTerm a b q =
      RNotes.PartI.Chapter09.Entry_9_2_2.literalRightTerm a b q :=
    funext (RNotes.PartI.Chapter09.Entry_9_2_2.homogeneous_eq_literal a b q hb)
  rw [← he']
  exact hH


end RamanujanLostNotebook.PartI

open RamanujanLostNotebook.PartI
theorem solution (q : ℂ) (a b : ℂ) (hq : ‖q‖ < 1) (hb : b ≠ 0)
    (hden : ∀ n : ℕ, qPoch (b * q) q n ≠ 0) :
    Summable (ch09PhiTerm q b a) ∧
    Summable (fun n : ℕ => ((((((qPoch (((-a) * q) / b) q n) * (a ^ n)) * (b ^ n)) * (q ^ ((n * ((3 * n) + 1)) / 2))) * (1 + (a * (q ^ ((2 * n) + 1))))) / (qPoch (b * q) q n))) ∧
    (ch09Phi q b a) = (∑' n : ℕ, ((((((qPoch (((-a) * q) / b) q n) * (a ^ n)) * (b ^ n)) * (q ^ ((n * ((3 * n) + 1)) / 2))) * (1 + (a * (q ^ ((2 * n) + 1))))) / (qPoch (b * q) q n))) := by
  have hd : RNotes.PartI.Chapter09.Entry_9_2_1.DenominatorAdmissible b q := by
    intro n
    rw [← entry922_qPoch]
    exact hden n
  have hleft : ch09PhiTerm q b a =
      RNotes.PartI.Chapter09.Entry_9_2_1.phiTerm b q a := by
    funext n
    simp only [ch09PhiTerm, RNotes.PartI.Chapter09.Entry_9_2_1.phiTerm, entry922_qPoch]
  have hright :
      (fun n : ℕ => qPoch ((-a) * q / b) q n * a ^ n * b ^ n *
        q ^ (n * (3 * n + 1) / 2) * (1 + a * q ^ (2 * n + 1)) /
        qPoch (b * q) q n) =
      RNotes.PartI.Chapter09.Entry_9_2_2.literalRightTerm a b q := by
    funext n
    simp only [RNotes.PartI.Chapter09.Entry_9_2_2.literalRightTerm, entry922_qPoch]
  have hphi : ch09Phi q b a = RNotes.PartI.Chapter09.Entry_9_2_1.phi b q a := by
    unfold ch09Phi RNotes.PartI.Chapter09.Entry_9_2_1.phi
    rw [hleft]
  have hF := RNotes.PartI.Chapter09.Entry_9_2_1.phiTerm_summable b q a hq
  have hR := entry922_right_summable a b q hq hb
  have hid := RNotes.PartI.Chapter09.Entry_9_2_2.identity a b q hq hd hb
  refine ⟨?_, ?_, ?_⟩
  · rw [hleft]
    exact hF
  · rw [hright]
    exact hR
  · rw [hphi]
    change RNotes.PartI.Chapter09.Entry_9_2_1.phi b q a =
      ∑' n : ℕ, (qPoch ((-a) * q / b) q n * a ^ n * b ^ n *
        q ^ (n * (3 * n + 1) / 2) * (1 + a * q ^ (2 * n + 1)) /
        qPoch (b * q) q n)
    rw [hright]
    exact hid
