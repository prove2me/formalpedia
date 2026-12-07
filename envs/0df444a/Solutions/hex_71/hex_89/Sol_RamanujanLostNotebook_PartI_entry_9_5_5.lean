-- Prove2me | solution 1 for RamanujanLostNotebook.PartI.entry_9_5_5
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-06T17:17:09.241955+00:00
-- url     : https://prove2.me/submissions/653b0353-b955-4fc6-bed0-e2b68c8ed1d4

import Definitions.hex_07.hex_a4.Def_RamanujanLostNotebook_PartI_shared_qPoch
import Definitions.hex_a5.hex_6f.Def_RNotes_PartI_Chapter09_Entry_9_5_1
import Mathlib

/-!
# Prove2Me node `RamanujanLostNotebook.PartI.entry_9_5_5`

Title: Complex substitution companion with corrected denominator.
Source: G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 9, Entry 9.5.5, p. 239.
Follows from: no rnote counterpart found; prove from the platform definitions.
-/
namespace RamanujanLostNotebook.PartI
end RamanujanLostNotebook.PartI

open RamanujanLostNotebook.PartI
theorem solution (q : ℂ) (hq : ‖q‖ < 1) :
    Summable (fun n : ℕ => (((-(q ^ 2)) ^ ((n * (n + 1)) / 2)) / (qPoch (-q) (-(q ^ 2)) (n + 1)))) ∧
    Summable (fun n : ℕ => ((((-1 : ℂ) ^ ((n * (n + 1)) / 2)) * (q ^ (((3 * n) * n) + (2 * n)))) * (1 - (((-1 : ℂ) ^ n) * (q ^ ((2 * n) + 1)))))) ∧
    (∑' n : ℕ, (((-(q ^ 2)) ^ ((n * (n + 1)) / 2)) / (qPoch (-q) (-(q ^ 2)) (n + 1)))) = (∑' n : ℕ, ((((-1 : ℂ) ^ ((n * (n + 1)) / 2)) * (q ^ (((3 * n) * n) + (2 * n)))) * (1 - (((-1 : ℂ) ^ n) * (q ^ ((2 * n) + 1)))))) := by
  let I : ℂ := Complex.I
  let z : ℂ := I*q
  let a : ℂ := -I
  have hI : I^2 = -1 := Complex.I_sq
  have hz : ‖z‖ < 1 := by simpa [z,I,norm_mul] using hq
  have haz : a*z = q := by
    dsimp [a,z]
    linear_combination -q*hI
  have hz2 : z^2 = -(q^2) := by
    dsimp [z]
    rw [mul_pow,hI]
    ring
  have hp (x Q : ℂ) (n : ℕ) :
      qPoch x Q n = RNotes.Upstream.finiteQPoch x Q n := by
    induction n with
    | zero => simp [qPoch,RNotes.Upstream.finiteQPoch_zero]
    | succ n ih =>
      rw [RNotes.Upstream.finiteQPoch_succ, ← ih]
      simp only [qPoch,Finset.prod_range_succ]
  have hd := RNotes.PartI.Chapter09.Entry_9_5_1.regularLocus a z hz
    (by rw [haz]; exact hq)
  have hL (n : ℕ) :
      RNotes.PartI.Chapter09.Entry_9_5_1.literalLeftTerm a z n =
      (((-(q ^ 2)) ^ ((n * (n + 1)) / 2)) / (qPoch (-q) (-(q ^ 2)) (n + 1))) := by
    have ht : 2 * (n*(n+1)/2) = n*(n+1) := by
      have h := RNotesQseries.two_mul_triangular n
      change 2*(n*(n+1)/2)=n*(n+1) at h
      exact h
    have ha2 : a^2 = -1 := by dsimp [a]; rw [neg_pow]; norm_num [hI]
    unfold RNotes.PartI.Chapter09.Entry_9_5_1.literalLeftTerm
    rw [show -a*z = -q by rw [neg_mul,haz],hz2,← hp,
      pow_mul a 2 n,ha2,← mul_pow,show (-1:ℂ)*(-1)=1 by norm_num,one_pow,one_mul,
      ← ht,pow_mul,hz2]
    <;> simp
  have hR (n : ℕ) :
      RNotes.PartI.Chapter09.Entry_9_5_1.literalRightTerm a z n =
      ((((-1 : ℂ) ^ ((n * (n + 1)) / 2)) * (q ^ (((3 * n) * n) + (2 * n)))) * (1 - (((-1 : ℂ) ^ n) * (q ^ ((2 * n) + 1))))) := by
    have ht : 2*(n*(n+1)/2)=n*(n+1) := by
      have h := RNotesQseries.two_mul_triangular n
      change 2*(n*(n+1)/2)=n*(n+1) at h
      exact h
    have hI4 : I^4 = 1 := by rw [show (4:ℕ)=2*2 by decide,pow_mul,hI]; norm_num
    have ha : a = I^3 := by
      dsimp [a]
      rw [show (3:ℕ)=2+1 by decide,pow_add,hI,pow_one]
      ring
    have he : 3*(3*n)+(3*n*n+2*n) = 2*(n*(n+1)/2)+4*(n*(n+1)/2+2*n) := by
      calc
        3*(3*n)+(3*n*n+2*n) = 3*(n*(n+1))+8*n := by ring
        _ = _ := by omega
    have hphase : a^(3*n)*I^(3*n*n+2*n) = (-1:ℂ)^(n*(n+1)/2) := by
      rw [ha,← pow_mul,← pow_add,he,pow_add,pow_mul I 2,hI,pow_mul I 4,hI4,one_pow,mul_one]
    have hlast : a*z^(2*n+1) = (-1:ℂ)^n*q^(2*n+1) := by
      rw [pow_succ',← mul_assoc,haz,pow_mul z 2 n,hz2,neg_pow,← pow_mul,pow_succ']
      ring
    unfold RNotes.PartI.Chapter09.Entry_9_5_1.literalRightTerm
    rw [hlast]
    conv_lhs => rw [show z^(3*n*n+2*n) = I^(3*n*n+2*n)*q^(3*n*n+2*n) by exact mul_pow I q _, ← mul_assoc,hphase]
  have hsL := RNotes.PartI.Chapter09.Entry_9_5_1.literalLeftTerm_summable a z hz hd
  have hsR := RNotes.PartI.Chapter09.Entry_9_5_1.literalRightTerm_summable a z hz
  have hid := RNotes.PartI.Chapter09.Entry_9_5_1.identity a z hz hd
  unfold RNotes.PartI.Chapter09.Entry_9_5_1.literalStatement
    RNotes.PartI.Chapter09.Entry_9_5_1.literalLeftSeries
    RNotes.PartI.Chapter09.Entry_9_5_1.literalRightSeries at hid
  exact ⟨hsL.congr hL,hsR.congr hR,(tsum_congr hL).symm.trans (hid.trans (tsum_congr hR))⟩
