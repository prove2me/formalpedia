-- Prove2me | solution 1 for RamanujanLostNotebook.PartI.lemma_8_2_6
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-14T07:26:53.693229+00:00
-- url     : https://prove2.me/submissions/3fe47217-6512-459c-b7cd-1a42d14f26aa

import Definitions.hex_07.hex_a4.Def_RamanujanLostNotebook_PartI_shared_qPoch
import Definitions.hex_c6.hex_5f.Def_RamanujanLostNotebook_PartI_shared_qPochInf
import Definitions.hex_c8.hex_8b.Def_RNotes_PartI_Chapter08_Entry_8_2_2_Continuant
import Definitions.hex_c3.hex_68.Def_RNotes_Foundation_FiniteQPochhammer
import Mathlib

set_option linter.all false
set_option linter.deprecated false

/-!
# Prove2Me node `RamanujanLostNotebook.PartI.lemma_8_2_6`

Title: Companion cubic-root q-series product.
Source: G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 8, Lemma 8.2.6, p. 206, eq. (8.2.17).
Follows from: `RNotes.PartI.Chapter08.Entry_8_2_2_Continuant.confluentF_rVal_one_plus_omega_q`. (8.2.17): `confluentF rVal q 1 + omega * confluentF rVal q q = -omega^2 * qPochInf (omega*q) q * qPochInf q (q^3)` is the node at w = omega (rVal = -omega, confluentF r q t = ∑ r^n q^(n(n+1)/2) t^n / ((q;q)_n (r^2 q;q)_n)); w = omega^2 is `confluentF_sVal_one_plus_omega_sq_q` in the same file (by conjugation; the docstring's 'still sorry' is stale, the proof has no
sorry). Confidence medium-high.
Difference: The node states both primitive cube roots w (`w ^ 3 = 1`, `w ≠ 1`); rnote has two theorems, one for omega = exp(2 pi i/3) and one for omega^2; the case split on w needs the lemma that a primitive cube root is omega or omega^2.
Difference: rnote's form is the cleared equation `F(1) + omega F(q) = -omega^2 (omega q;q)_∞ (q;q^3)_∞`; the node divides by `qPochInf (w q) q` (nonzero for |q| < 1, `Entry_8_3_1_EventualRegular.product_hypotheses`) and multiplies by `-w`.
Difference: The node adds `Summable` conjuncts for S0 and S1; rnote has `ConfluentBasis.confluentTerm_summable r q t hq (hrnorm : ‖r‖ = 1)`.
Difference: rnote `confluentF` is a `tsum` with `finiteQPoch` and `RNotesQseries.triangular n` (= n(n+1)/2); the node's series has `q ^ (n * (n + 1) / 2)` and `qPoch` (equal by `RNotes.finiteQPoch_eq_prod_range`); S1 has the extra factor `q ^ n` (t = q).
-/
namespace RamanujanLostNotebook.PartI
private theorem e826_term (q w t : ℂ) (n : ℕ) :
    (-w) ^ n * q ^ (n * (n + 1) / 2) * t ^ n /
        (qPoch q q n * qPoch (w ^ 2 * q) q n) =
      RNotes.PartI.Chapter08.ConfluentBasis.confluentTerm (-w) q t n := by
  have hp1 := RNotes.finiteQPoch_eq_prod_range q q n
  have hp2 := RNotes.finiteQPoch_eq_prod_range (w ^ 2 * q) q n
  unfold RNotes.PartI.Chapter08.ConfluentBasis.confluentTerm
    RNotes.PartI.Chapter08.ConfluentBasis.confluentCoeff
  rw [show (-w) ^ 2 = w ^ 2 by ring, hp1, hp2]
  change _ = (-w) ^ n * q ^ (n * (n + 1) / 2) /
    (qPoch q q n * qPoch (w ^ 2 * q) q n) * t ^ n
  ring

private theorem e826_term0 (q w : ℂ) (n : ℕ) :
    (-w) ^ n * q ^ (n * (n + 1) / 2) /
        (qPoch q q n * qPoch (w ^ 2 * q) q n) =
      RNotes.PartI.Chapter08.ConfluentBasis.confluentTerm (-w) q 1 n := by
  simpa only [one_pow, mul_one] using e826_term q w 1 n

private theorem e826_termq (q w : ℂ) (n : ℕ) :
    (-w) ^ n * q ^ (n * (n + 1) / 2 + n) /
        (qPoch q q n * qPoch (w ^ 2 * q) q n) =
      RNotes.PartI.Chapter08.ConfluentBasis.confluentTerm (-w) q q n := by
  rw [pow_add]
  calc
    _ = (-w) ^ n * q ^ (n * (n + 1) / 2) * q ^ n /
        (qPoch q q n * qPoch (w ^ 2 * q) q n) := by ring
    _ = _ := e826_term q w q n

private theorem e826_roots (w : ℂ) (hw : w ^ 3 = 1) (hw1 : w ≠ 1) :
    w = RNotes.PartI.Chapter08.Entry_8_2_2.omega ∨
      w = RNotes.PartI.Chapter08.Entry_8_2_2.omega ^ 2 := by
  let ω := RNotes.PartI.Chapter08.Entry_8_2_2.omega
  have hpolyw : w ^ 2 + w + 1 = 0 := by
    have he : (w - 1) * (w ^ 2 + w + 1) = 0 := by
      calc
        _ = w ^ 3 - 1 := by ring
        _ = 0 := by rw [hw]; ring
    exact (mul_eq_zero.mp he).resolve_left (sub_ne_zero.mpr hw1)
  have hpolyω : ω ^ 2 + ω + 1 = 0 :=
    RNotes.PartI.Chapter08.Entry_8_2_2_Omega.omega_squared_add_omega_add_one
  have hf : (w - ω) * (w + ω + 1) = 0 := by
    linear_combination hpolyw - hpolyω
  rcases mul_eq_zero.mp hf with h | h
  · exact Or.inl (sub_eq_zero.mp h)
  · right
    have he : ω ^ 2 = -ω - 1 := by
      linear_combination hpolyω
    change w = ω ^ 2
    calc
      w = -ω - 1 := by linear_combination h
      _ = ω ^ 2 := he.symm

private theorem e826_poch_ne (q w : ℂ) (hq : ‖q‖ < 1) (hw : w ^ 3 = 1) :
    qPochInf (w * q) q ≠ 0 := by
  have hnorm : ‖w‖ = 1 := by
    have hnorm3 : ‖w‖ ^ 3 = (1 : ℝ) := by
      rw [← norm_pow, hw, norm_one]
    have hn : 0 ≤ ‖w‖ := norm_nonneg _
    have hx : 0 < ‖w‖ ^ 2 + ‖w‖ + 1 := by positivity
    have hfactor : (‖w‖ - 1) * (‖w‖ ^ 2 + ‖w‖ + 1) = 0 := by
      calc
        _ = ‖w‖ ^ 3 - 1 := by ring
        _ = 0 := by rw [hnorm3]; ring
    exact sub_eq_zero.mp ((mul_eq_zero.mp hfactor).resolve_right hx.ne')
  have hwq : ‖w * q‖ < 1 := by
    rw [norm_mul, hnorm, one_mul]
    exact hq
  change RNotes.qPochhammerInfinity (w * q) q ≠ 0
  exact RNotes.qPochhammerInfinity_ne_zero_of_norm_lt_one (w * q) q hwq hq

private theorem e826_core (q w : ℂ) (hq : ‖q‖ < 1)
    (hw : w ^ 3 = 1)
    (hval : RNotes.PartI.Chapter08.ConfluentBasis.confluentF (-w) q 1 +
        w * RNotes.PartI.Chapter08.ConfluentBasis.confluentF (-w) q q =
      -(w ^ 2) * qPochInf (w * q) q * qPochInf q (q ^ 3))
    (hnorm : ‖w‖ = 1) :
    Summable (fun n : ℕ => (-w) ^ n * q ^ (n * (n + 1) / 2) /
        (qPoch q q n * qPoch (w ^ 2 * q) q n)) ∧
    Summable (fun n : ℕ => (-w) ^ n * q ^ (n * (n + 1) / 2 + n) /
        (qPoch q q n * qPoch (w ^ 2 * q) q n)) ∧
    -w / qPochInf (w * q) q *
      ((∑' n : ℕ, (fun n : ℕ => (-w) ^ n * q ^ (n * (n + 1) / 2) /
          (qPoch q q n * qPoch (w ^ 2 * q) q n)) n) +
        w * (∑' n : ℕ, (fun n : ℕ => (-w) ^ n * q ^ (n * (n + 1) / 2 + n) /
          (qPoch q q n * qPoch (w ^ 2 * q) q n)) n)) =
      qPochInf q (q ^ 3) := by
  have hrnorm : ‖-w‖ = 1 := by simpa only [norm_neg] using hnorm
  have hs0 := RNotes.PartI.Chapter08.ConfluentBasis.confluentTerm_summable
    (-w) q 1 hq hrnorm
  have hsq := RNotes.PartI.Chapter08.ConfluentBasis.confluentTerm_summable
    (-w) q q hq hrnorm
  have he0 : (fun n : ℕ => (-w) ^ n * q ^ (n * (n + 1) / 2) /
      (qPoch q q n * qPoch (w ^ 2 * q) q n)) =
      RNotes.PartI.Chapter08.ConfluentBasis.confluentTerm (-w) q 1 := by
    funext n
    exact e826_term0 q w n
  have heq : (fun n : ℕ => (-w) ^ n * q ^ (n * (n + 1) / 2 + n) /
      (qPoch q q n * qPoch (w ^ 2 * q) q n)) =
      RNotes.PartI.Chapter08.ConfluentBasis.confluentTerm (-w) q q := by
    funext n
    exact e826_termq q w n
  rw [he0, heq]
  refine ⟨hs0, hsq, ?_⟩
  change -w / qPochInf (w * q) q *
    (RNotes.PartI.Chapter08.ConfluentBasis.confluentF (-w) q 1 +
      w * RNotes.PartI.Chapter08.ConfluentBasis.confluentF (-w) q q) =
    qPochInf q (q ^ 3)
  rw [hval]
  have hp : qPochInf (w * q) q ≠ 0 := e826_poch_ne q w hq hw
  field_simp [hp]
  linear_combination (qPochInf q (q ^ 3)) * hw

end RamanujanLostNotebook.PartI

open RamanujanLostNotebook.PartI
theorem solution (q w : ℂ) (hq : ‖q‖ < 1) (hw : w ^ 3 = 1) (hw1 : w ≠ 1) :
    Summable (fun n : ℕ => (-w) ^ n * q ^ (n * (n + 1) / 2) / (qPoch q q n * qPoch (w ^ 2 * q) q n)) ∧ Summable (fun n : ℕ => (-w) ^ n * q ^ (n * (n + 1) / 2 + n) / (qPoch q q n * qPoch (w ^ 2 * q) q n)) ∧
    -w / qPochInf (w * q) q * ((∑' n : ℕ, (fun n : ℕ => (-w) ^ n * q ^ (n * (n + 1) / 2) / (qPoch q q n * qPoch (w ^ 2 * q) q n)) n) + w * (∑' n : ℕ, (fun n : ℕ => (-w) ^ n * q ^ (n * (n + 1) / 2 + n) / (qPoch q q n * qPoch (w ^ 2 * q) q n)) n)) = qPochInf q (q ^ 3) := by
  rcases e826_roots w hw hw1 with he | he
  · subst w
    have hw3 : RNotes.PartI.Chapter08.Entry_8_2_2.omega ^ 3 = 1 :=
      RNotes.PartI.Chapter08.Entry_8_2_2_Omega.omega_cubed
    have h := RNotes.PartI.Chapter08.Entry_8_2_2_Continuant.confluentF_rVal_one_plus_omega_q q hq
    have hnorm := RNotes.PartI.Chapter08.Entry_8_2_2_Omega.omega_norm_one
    apply e826_core q RNotes.PartI.Chapter08.Entry_8_2_2.omega hq hw3 ?_ hnorm
    convert h using 1
    · rfl
    · rfl
  · subst w
    let ω : ℂ := RNotes.PartI.Chapter08.Entry_8_2_2.omega
    have hω3 : ω ^ 3 = 1 :=
      RNotes.PartI.Chapter08.Entry_8_2_2_Omega.omega_cubed
    have hw3 : (ω ^ 2) ^ 3 = 1 := by rw [← pow_mul, show 2 * 3 = 3 * 2 by omega, pow_mul, hω3]; norm_num
    have hs : ω ^ 4 = ω := by
      rw [show 4 = 3 + 1 by omega, pow_add, hω3]
      ring
    have h := RNotes.PartI.Chapter08.Entry_8_2_2_Continuant.confluentF_sVal_one_plus_omega_sq_q q hq
    have hnorm : ‖ω ^ 2‖ = 1 := by
      rw [norm_pow, RNotes.PartI.Chapter08.Entry_8_2_2_Omega.omega_norm_one]
      norm_num
    have h4 : (ω ^ 2) ^ 2 = ω := by
      calc
        (ω ^ 2) ^ 2 = ω ^ 4 := by ring
        _ = ω := hs
    apply e826_core q (ω ^ 2) hq hw3 ?_ hnorm
    rw [h4]
    change
      RNotes.PartI.Chapter08.Entry_8_2_2_Continuant.confluentF
          (-RNotes.PartI.Chapter08.Entry_8_2_2.omega ^ 2) q 1 +
        RNotes.PartI.Chapter08.Entry_8_2_2.omega ^ 2 *
          RNotes.PartI.Chapter08.Entry_8_2_2_Continuant.confluentF
            (-RNotes.PartI.Chapter08.Entry_8_2_2.omega ^ 2) q q =
        -RNotes.PartI.Chapter08.Entry_8_2_2.omega *
          RNotes.PartI.Chapter08.Entry_8_2_2.qPochInf
            (RNotes.PartI.Chapter08.Entry_8_2_2.omega ^ 2 * q) q *
          RNotes.PartI.Chapter08.Entry_8_2_2.qPochInf q (q ^ 3)
    exact h
