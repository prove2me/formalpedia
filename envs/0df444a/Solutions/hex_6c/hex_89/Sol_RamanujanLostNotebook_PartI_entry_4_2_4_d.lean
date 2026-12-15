-- Prove2me | solution 1 for RamanujanLostNotebook.PartI.entry_4_2_4_d
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-15T03:08:42.39536+00:00
-- url     : https://prove2.me/submissions/7874a79a-8707-49a4-888a-8802492ba0ab

import Definitions.hex_92.hex_1d.Def_RamanujanLostNotebook_PartI_ch04_ch04AlternatingTerm
import Definitions.hex_5a.hex_f7.Def_RamanujanLostNotebook_PartI_ch04_ch04ProductTrunc
import Definitions.hex_14.hex_4c.Def_RamanujanLostNotebook_PartI_ch04_ch04U
import Definitions.hex_84.hex_1c.Def_RamanujanLostNotebook_PartI_shared_eulerF
import Definitions.hex_c6.hex_5f.Def_RamanujanLostNotebook_PartI_shared_qPochInf
import Definitions.hex_ce.hex_02.Def_RNotes_PartI_Chapter01_Entry_1_3_1_Products
import Definitions.hex_ec.hex_b2.Def_RNotesQseries_Pending_JTP_FormalPS_Pentagonal
import Definitions.hex_75.hex_b5.Def_RNotesQseries_Chapter19
import Definitions.hex_45.hex_50.Def_RNotes_PartIII_Chapter06_Entry_6_4_3_ProductSeries
import Definitions.hex_17.hex_89.Def_RNotes_P2M_PartI_entry_4_2_4_aux
import Mathlib

section

set_option linter.all false
set_option linter.deprecated false

/-!
# Prove2Me node `RamanujanLostNotebook.PartI.corollary_4_2_2_f`

Title: Sign of u coefficients in residue 1.
Source: G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 4, Corollary 4.2.2, p. 113, eq. (4.2.32).
Follows from: no rnote counterpart found; prove from the platform definitions.
-/
namespace RamanujanLostNotebook.PartI
open scoped BigOperators
open Filter Topology
open PowerSeries

noncomputable section

/- Analytic realization of the stabilized denominator products. -/
open RNotesQseries.Pending.JTPFormalPSPentagonal

/- Bilateral theta coefficients and the two exact five-sections. -/
/-! ## Five-sections at all residues -/

/- Exact connection to the platform polynomial: no convergence assumptions. -/
end
end RamanujanLostNotebook.PartI

open RamanujanLostNotebook.PartI
open scoped BigOperators
open Filter Topology
open PowerSeries
open RNotesQseries.Pending.JTPFormalPSPentagonal
end


set_option linter.all false
set_option linter.deprecated false

/-!
# Prove2Me node `RamanujanLostNotebook.PartI.entry_4_2_4_d`

Title: Five-section u coefficients, residue 3.
Source: G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 4, Entry 4.2.4, p. 112, eq. (4.2.23).
Follows from: no rnote counterpart found; prove from the platform definitions.
-/
namespace RamanujanLostNotebook.PartI
open scoped BigOperators
open Filter Topology
open PowerSeries
open RNotesQseries.PartIV.Ch19

noncomputable section

/-- The exponent of the residue-3 theta series, first summand. -/
lemma r4uE_14_61 (n : ℤ) : (r4uE 14 61 0 n : ℤ) = (75*n^2 - 47*n) / 2 := by
  have h := r4uE2 14 61 0 n
  norm_num at h
  symm
  apply Int.ediv_eq_of_eq_mul_left (by norm_num)
  linear_combination -h

/-- The exponent of the residue-3 theta series, second summand. -/
lemma r4uE_11_64 (n : ℤ) : (r4uE 11 64 0 n : ℤ) = (75*n^2 - 53*n) / 2 := by
  have h := r4uE2 11 64 0 n
  norm_num at h
  symm
  apply Int.ediv_eq_of_eq_mul_left (by norm_num)
  linear_combination -h

/-- Termwise identification of the first alternating series with a theta term. -/
lemma ch04AlternatingTerm_14_61 (q : ℂ) (n : ℤ) :
    ch04AlternatingTerm 75 (-47) 0 q n = RNotes.ramanujanThetaTerm (-(q^14)) (-(q^61)) n := by
  have hA : -(q^14) = (-1 : ℂ) * q^14 := by ring
  have hB : -(q^61) = (-1 : ℂ) * q^61 := by ring
  have hexp : ((75*n^2 + (-47)*n + 0) / 2).toNat =
      14 * RNotes.thetaForwardExponent n + 61 * RNotes.thetaBackwardExponent n := by
    rw [show 14 * RNotes.thetaForwardExponent n + 61 * RNotes.thetaBackwardExponent n =
        r4uE 14 61 0 n by rw [r4uE]; ring]
    apply Int.ofNat_inj.mp
    have hnonneg : (0:ℤ) ≤ (75*n^2 + (-47)*n + 0) / 2 := by
      rw [show 75*n^2 + (-47)*n + 0 = 75*n^2 - 47*n by ring, ← r4uE_14_61 n]
      exact Int.natCast_nonneg _
    rw [Int.toNat_of_nonneg hnonneg]
    rw [show 75*n^2 + (-47)*n + 0 = 75*n^2 - 47*n by ring]
    exact (r4uE_14_61 n).symm
  rw [ch04AlternatingTerm, RNotes.ramanujanThetaTerm, hA, hB, hexp]
  simp only [mul_pow, pow_add, pow_mul]
  rw [← thetaExponentSum_sign n, pow_add]
  ring

/-- Termwise identification of the second alternating series with a theta term. -/
lemma ch04AlternatingTerm_11_64 (q : ℂ) (n : ℤ) :
    ch04AlternatingTerm 75 (-53) 0 q n = RNotes.ramanujanThetaTerm (-(q^11)) (-(q^64)) n := by
  have hA : -(q^11) = (-1 : ℂ) * q^11 := by ring
  have hB : -(q^64) = (-1 : ℂ) * q^64 := by ring
  have hexp : ((75*n^2 + (-53)*n + 0) / 2).toNat =
      11 * RNotes.thetaForwardExponent n + 64 * RNotes.thetaBackwardExponent n := by
    rw [show 11 * RNotes.thetaForwardExponent n + 64 * RNotes.thetaBackwardExponent n =
        r4uE 11 64 0 n by rw [r4uE]; ring]
    apply Int.ofNat_inj.mp
    have hnonneg : (0:ℤ) ≤ (75*n^2 + (-53)*n + 0) / 2 := by
      rw [show 75*n^2 + (-53)*n + 0 = 75*n^2 - 53*n by ring, ← r4uE_11_64 n]
      exact Int.natCast_nonneg _
    rw [Int.toNat_of_nonneg hnonneg]
    rw [show 75*n^2 + (-53)*n + 0 = 75*n^2 - 53*n by ring]
    exact (r4uE_11_64 n).symm
  rw [ch04AlternatingTerm, RNotes.ramanujanThetaTerm, hA, hB, hexp]
  simp only [mul_pow, pow_add, pow_mul]
  rw [← thetaExponentSum_sign n, pow_add]
  ring

end
end RamanujanLostNotebook.PartI

open RamanujanLostNotebook.PartI
open scoped BigOperators
open Filter Topology
open PowerSeries
open RNotesQseries.PartIV.Ch19
theorem solution (q : ℂ) (hq : ‖q‖ < 1) :
    eulerF q ≠ 0 ∧ Summable (ch04AlternatingTerm 75 (-47) 0 q) ∧ Summable (ch04AlternatingTerm 75 (-53) 0 q) ∧
    HasSum (fun n : ℕ => (ch04U (5 * n + 3) : ℂ) * q ^ n)
      (-(q ^ 3 * ((∑' n : ℤ, ch04AlternatingTerm 75 (-47) 0 q n) - q ^ 1 * (∑' n : ℤ, ch04AlternatingTerm 75 (-53) 0 q n)) / eulerF q)) := by
  have heuler : eulerF q ≠ 0 := by
    rw [eulerF_eq_eulerFunction]
    exact RNotes.qPochhammerInfinity_ne_zero_of_norm_lt_one q q hq hq
  have hq14 : ‖(-(q^14)) * (-(q^61))‖ < 1 := by
    rw [neg_mul_neg, ← pow_add, norm_pow]
    exact pow_lt_one₀ (norm_nonneg q) hq (by norm_num)
  have hq11 : ‖(-(q^11)) * (-(q^64))‖ < 1 := by
    rw [neg_mul_neg, ← pow_add, norm_pow]
    exact pow_lt_one₀ (norm_nonneg q) hq (by norm_num)
  have hs14 : Summable (ch04AlternatingTerm 75 (-47) 0 q) :=
    (RNotes.thetaSummable_of_norm_mul_lt_one (-(q^14)) (-(q^61)) hq14).congr
      (fun n => (ch04AlternatingTerm_14_61 q n).symm)
  have hs11 : Summable (ch04AlternatingTerm 75 (-53) 0 q) :=
    (RNotes.thetaSummable_of_norm_mul_lt_one (-(q^11)) (-(q^64)) hq11).congr
      (fun n => (ch04AlternatingTerm_11_64 q n).symm)
  have htheta14 : (∑' n : ℤ, ch04AlternatingTerm 75 (-47) 0 q n) =
      RNotes.ramanujanTheta (-(q^14)) (-(q^61)) := by
    rw [show (∑' n : ℤ, ch04AlternatingTerm 75 (-47) 0 q n) =
        ∑' n : ℤ, RNotes.ramanujanThetaTerm (-(q^14)) (-(q^61)) n from
      tsum_congr (fun n => ch04AlternatingTerm_14_61 q n)]
    rfl
  have htheta11 : (∑' n : ℤ, ch04AlternatingTerm 75 (-53) 0 q n) =
      RNotes.ramanujanTheta (-(q^11)) (-(q^64)) := by
    rw [show (∑' n : ℤ, ch04AlternatingTerm 75 (-53) 0 q n) =
        ∑' n : ℤ, RNotes.ramanujanThetaTerm (-(q^11)) (-(q^64)) n from
      tsum_congr (fun n => ch04AlternatingTerm_11_64 q n)]
    rfl
  have hG6411 := r4u4_G_complement_eval 64 11 75 (by decide) (by decide) (by decide) (by decide) q hq
  have hG6114 := r4u4_G_complement_eval 61 14 75 (by decide) (by decide) (by decide) (by decide) q hq
  have hX4 := r4u4_Eval_Xpow_mul 4 hG6411
  have hX3 := r4u4_Eval_Xpow_mul 3 hG6114
  have hsum := r4uEval_sub hX4 hX3
  rw [← r4uC_sectionR3] at hsum
  have hsum' : HasSum (fun n : ℕ => (ch04U (5*n+3) : ℂ) * q^n)
      (q^4 * (RNotes.ramanujanTheta (-(q^64)) (-(q^11)) / eulerF q) -
        q^3 * (RNotes.ramanujanTheta (-(q^61)) (-(q^14)) / eulerF q)) := by
    refine hsum.congr_fun ?_
    intro n
    rw [r4u4_SectionR_coeff 3 n]
  refine ⟨heuler, hs14, hs11, ?_⟩
  rw [htheta14, htheta11]
  have hval : q^4 * (RNotes.ramanujanTheta (-(q^64)) (-(q^11)) / eulerF q) -
        q^3 * (RNotes.ramanujanTheta (-(q^61)) (-(q^14)) / eulerF q) =
      -(q^3 * (RNotes.ramanujanTheta (-(q^14)) (-(q^61)) -
        q^1 * RNotes.ramanujanTheta (-(q^11)) (-(q^64))) / eulerF q) := by
    rw [r4u4_ramanujanTheta_swap (-(q^64)) (-(q^11)),
      r4u4_ramanujanTheta_swap (-(q^61)) (-(q^14))]
    rw [pow_one]
    field_simp [heuler]
    ring
  rw [← hval]
  exact hsum'
