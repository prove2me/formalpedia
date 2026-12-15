-- Prove2me | solution 1 for RamanujanLostNotebook.PartI.entry_4_2_4_b
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-15T03:08:36.661958+00:00
-- url     : https://prove2.me/submissions/b198e1f7-1a9f-4c7c-a160-ba324c70a62b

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
# Prove2Me node `RamanujanLostNotebook.PartI.entry_4_2_4_b`

Title: Five-section u coefficients, residue 1.
Source: G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 4, Entry 4.2.4, p. 112, eq. (4.2.21).
Follows from: no rnote counterpart found; prove from the platform definitions.
-/
namespace RamanujanLostNotebook.PartI
open scoped BigOperators
open Filter Topology
open PowerSeries
open RNotesQseries.PartIV.Ch19

noncomputable section

/-- The exponent of the residue-1 theta series, first summand. -/
lemma r4uE_31_44 (n : ℤ) : (r4uE 31 44 0 n : ℤ) = (75*n^2 - 13*n) / 2 := by
  have h := r4uE2 31 44 0 n
  norm_num at h
  symm
  apply Int.ediv_eq_of_eq_mul_left (by norm_num)
  linear_combination -h

/-- The exponent of the residue-1 theta series, second summand. -/
lemma r4uE_19_56 (n : ℤ) : (r4uE 19 56 0 n : ℤ) = (75*n^2 - 37*n) / 2 := by
  have h := r4uE2 19 56 0 n
  norm_num at h
  symm
  apply Int.ediv_eq_of_eq_mul_left (by norm_num)
  linear_combination -h

/-- Termwise identification of the first alternating series with a theta term. -/
lemma ch04AlternatingTerm_31_44 (q : ℂ) (n : ℤ) :
    ch04AlternatingTerm 75 (-13) 0 q n = RNotes.ramanujanThetaTerm (-(q^31)) (-(q^44)) n := by
  have hA : -(q^31) = (-1 : ℂ) * q^31 := by ring
  have hB : -(q^44) = (-1 : ℂ) * q^44 := by ring
  have hexp : ((75*n^2 + (-13)*n + 0) / 2).toNat =
      31 * RNotes.thetaForwardExponent n + 44 * RNotes.thetaBackwardExponent n := by
    rw [show 31 * RNotes.thetaForwardExponent n + 44 * RNotes.thetaBackwardExponent n =
        r4uE 31 44 0 n by rw [r4uE]; ring]
    apply Int.ofNat_inj.mp
    have hnonneg : (0:ℤ) ≤ (75*n^2 + (-13)*n + 0) / 2 := by
      rw [show 75*n^2 + (-13)*n + 0 = 75*n^2 - 13*n by ring, ← r4uE_31_44 n]
      exact Int.natCast_nonneg _
    rw [Int.toNat_of_nonneg hnonneg]
    rw [show 75*n^2 + (-13)*n + 0 = 75*n^2 - 13*n by ring]
    exact (r4uE_31_44 n).symm
  rw [ch04AlternatingTerm, RNotes.ramanujanThetaTerm, hA, hB, hexp]
  simp only [mul_pow, pow_add, pow_mul]
  rw [← thetaExponentSum_sign n, pow_add]
  ring

/-- Termwise identification of the second alternating series with a theta term. -/
lemma ch04AlternatingTerm_19_56 (q : ℂ) (n : ℤ) :
    ch04AlternatingTerm 75 (-37) 0 q n = RNotes.ramanujanThetaTerm (-(q^19)) (-(q^56)) n := by
  have hA : -(q^19) = (-1 : ℂ) * q^19 := by ring
  have hB : -(q^56) = (-1 : ℂ) * q^56 := by ring
  have hexp : ((75*n^2 + (-37)*n + 0) / 2).toNat =
      19 * RNotes.thetaForwardExponent n + 56 * RNotes.thetaBackwardExponent n := by
    rw [show 19 * RNotes.thetaForwardExponent n + 56 * RNotes.thetaBackwardExponent n =
        r4uE 19 56 0 n by rw [r4uE]; ring]
    apply Int.ofNat_inj.mp
    have hnonneg : (0:ℤ) ≤ (75*n^2 + (-37)*n + 0) / 2 := by
      rw [show 75*n^2 + (-37)*n + 0 = 75*n^2 - 37*n by ring, ← r4uE_19_56 n]
      exact Int.natCast_nonneg _
    rw [Int.toNat_of_nonneg hnonneg]
    rw [show 75*n^2 + (-37)*n + 0 = 75*n^2 - 37*n by ring]
    exact (r4uE_19_56 n).symm
  rw [ch04AlternatingTerm, RNotes.ramanujanThetaTerm, hA, hB, hexp]
  simp only [mul_pow, pow_add, pow_mul]
  rw [← thetaExponentSum_sign n, pow_add]
  ring

/-- The residue-1 section of `r4uC`. -/
private theorem r4uC_sectionR1 :
    r4uSectionR 1 (r4uC ℂ) = -(X^2 * r4uG ℂ (fun k => ¬ r4uTriple 19 56 75 k)) -
      r4uG ℂ (fun k => ¬ r4uTriple 31 44 75 k) := by
  have hsec : r4uSectionR 1 = r4uSection := rfl
  rw [hsec]
  exact r4uC_section

end
end RamanujanLostNotebook.PartI

open RamanujanLostNotebook.PartI
open scoped BigOperators
open Filter Topology
open PowerSeries
open RNotesQseries.PartIV.Ch19
theorem solution (q : ℂ) (hq : ‖q‖ < 1) :
    eulerF q ≠ 0 ∧ Summable (ch04AlternatingTerm 75 (-13) 0 q) ∧ Summable (ch04AlternatingTerm 75 (-37) 0 q) ∧
    HasSum (fun n : ℕ => (ch04U (5 * n + 1) : ℂ) * q ^ n)
      (-(q ^ 0 * ((∑' n : ℤ, ch04AlternatingTerm 75 (-13) 0 q n) + q ^ 2 * (∑' n : ℤ, ch04AlternatingTerm 75 (-37) 0 q n)) / eulerF q)) := by
  have heuler : eulerF q ≠ 0 := by
    rw [eulerF_eq_eulerFunction]
    exact RNotes.qPochhammerInfinity_ne_zero_of_norm_lt_one q q hq hq
  have hq31 : ‖(-(q^31)) * (-(q^44))‖ < 1 := by
    rw [neg_mul_neg, ← pow_add, norm_pow]
    exact pow_lt_one₀ (norm_nonneg q) hq (by norm_num)
  have hq19 : ‖(-(q^19)) * (-(q^56))‖ < 1 := by
    rw [neg_mul_neg, ← pow_add, norm_pow]
    exact pow_lt_one₀ (norm_nonneg q) hq (by norm_num)
  have hs31 : Summable (ch04AlternatingTerm 75 (-13) 0 q) :=
    (RNotes.thetaSummable_of_norm_mul_lt_one (-(q^31)) (-(q^44)) hq31).congr
      (fun n => (ch04AlternatingTerm_31_44 q n).symm)
  have hs19 : Summable (ch04AlternatingTerm 75 (-37) 0 q) :=
    (RNotes.thetaSummable_of_norm_mul_lt_one (-(q^19)) (-(q^56)) hq19).congr
      (fun n => (ch04AlternatingTerm_19_56 q n).symm)
  have htheta31 : (∑' n : ℤ, ch04AlternatingTerm 75 (-13) 0 q n) =
      RNotes.ramanujanTheta (-(q^31)) (-(q^44)) := by
    rw [show (∑' n : ℤ, ch04AlternatingTerm 75 (-13) 0 q n) =
        ∑' n : ℤ, RNotes.ramanujanThetaTerm (-(q^31)) (-(q^44)) n from
      tsum_congr (fun n => ch04AlternatingTerm_31_44 q n)]
    rfl
  have htheta19 : (∑' n : ℤ, ch04AlternatingTerm 75 (-37) 0 q n) =
      RNotes.ramanujanTheta (-(q^19)) (-(q^56)) := by
    rw [show (∑' n : ℤ, ch04AlternatingTerm 75 (-37) 0 q n) =
        ∑' n : ℤ, RNotes.ramanujanThetaTerm (-(q^19)) (-(q^56)) n from
      tsum_congr (fun n => ch04AlternatingTerm_19_56 q n)]
    rfl
  have hG31 := r4u4_G_complement_eval 31 44 75 (by decide) (by decide) (by decide) (by decide) q hq
  have hG19 := r4u4_G_complement_eval 19 56 75 (by decide) (by decide) (by decide) (by decide) q hq
  have hX2 := r4u4_Eval_X2_mul hG19
  have hneg := r4u4_Eval_neg hX2
  have hsum := r4uEval_sub hneg hG31
  rw [← r4uC_sectionR1] at hsum
  have hsum' : HasSum (fun n : ℕ => (ch04U (5*n+1) : ℂ) * q^n)
      (-(q^2 * (RNotes.ramanujanTheta (-(q^19)) (-(q^56)) / eulerF q)) -
        (RNotes.ramanujanTheta (-(q^31)) (-(q^44)) / eulerF q)) := by
    refine hsum.congr_fun ?_
    intro n
    rw [r4u4_SectionR_coeff 1 n]
  refine ⟨heuler, hs31, hs19, ?_⟩
  rw [htheta31, htheta19]
  have hval : -(q^2 * (RNotes.ramanujanTheta (-(q^19)) (-(q^56)) / eulerF q)) -
        (RNotes.ramanujanTheta (-(q^31)) (-(q^44)) / eulerF q) =
      -(q^0 * (RNotes.ramanujanTheta (-(q^31)) (-(q^44)) +
        q^2 * RNotes.ramanujanTheta (-(q^19)) (-(q^56))) / eulerF q) := by
    rw [pow_zero, one_mul]
    field_simp [heuler]
    ring
  rw [← hval]
  exact hsum'
