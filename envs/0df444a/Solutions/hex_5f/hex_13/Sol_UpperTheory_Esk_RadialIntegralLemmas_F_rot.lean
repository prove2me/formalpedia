-- Prove2me | solution 1 for UpperTheory.Esk.RadialIntegralLemmas.F_rot
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T15:51:34.39139+00:00
-- url     : https://prove2.me/submissions/34ec8358-83f2-4eea-893c-c946e7303990

import Definitions.hex_88.hex_52.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_TorusKernels_ConjNeOne
import Definitions.hex_6f.hex_85.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_TorusKernels_RadialIntegralUnitCircleEq
import Definitions.hex_da.hex_6e.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_TorusKernels_ExistsFix
import Definitions.hex_3f.hex_73.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_TorusKernels_DualNumberUnitMulDecomposition
import Theorems.hex_5a.hex_46.Thm_UpperTheory_Esk_RadialIntegralLemmas_F_conj
import Theorems.hex_19.hex_ba.Thm_UpperTheory_Esk_RadialIntegralLemmas_comp_smul
import Theorems.hex_6b.hex_07.Thm_UpperTheory_Esk_RadialIntegralLemmas_U_integral
import Theorems.hex_62.hex_f7.Thm_UpperTheory_Esk_RadialIntegralLemmas_dr_mul
import Theorems.hex_eb.hex_ed.Thm_UpperTheory_Esk_RadialIntegralLemmas_dr_smul

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix
open scoped ENNReal NNReal ComplexConjugate
open UpperTheory UpperTheory.Esk UpperTheory.Esk.RadialIntegralLemmas
open UpperTheory.Esk
namespace UpperTheory.Esk.RadialIntegralLemmas
theorem _root_.solution (h1 : B1a) (h2 : B1b) (h3 : B1c) (h22 : B2) (h6 : B6) (k : ℕ) (hk : 4 ≤ k)
    (m : GL (Fin 2) ℝ) (a b : ℝ)
    (h00 : m 0 0 = a) (h01 : m 0 1 = b) (h10 : m 1 0 = -b) (h11 : m 1 1 = a) (hb : b ≠ 0) :
    Integrable (F k m) ∧ ∫ z, F k m z = eta a b ^ k / (1 - eta a b ^ 2) + eta a (-b) ^ k / (1 - eta a (-b) ^ 2) := by
  set m' := dr * m * dr with hm'
  have hdi : dr⁻¹ = dr := inv_eq_of_mul_eq_one_right dr_mul
  have hmm : dr⁻¹ * m' * dr = m := by
    rw [hdi, hm', ← mul_assoc, ← mul_assoc, dr_mul, one_mul, mul_assoc, dr_mul, mul_one]
  have ent : ∀ i j, m' i j = (!![(1 : ℝ), 0; 0, -1] * (m : Matrix (Fin 2) (Fin 2) ℝ) * !![(1 : ℝ), 0; 0, -1]) i j := by
    intro i j; simp [hm', dr]
  have e00 : m' 0 0 = a := by rw [ent]; simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.vecMul, dotProduct, h00]
  have e01 : m' 0 1 = -b := by rw [ent]; simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.vecMul, dotProduct, h01]
  have e10 : m' 1 0 = -(-b) := by rw [ent]; simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.vecMul, dotProduct, h10]
  have e11 : m' 1 1 = a := by rw [ent]; simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.vecMul, dotProduct, h11]
  obtain ⟨hI1, hJ1⟩ := U_integral h1 h2 h3 h22 h6 k hk m a b h00 h01 h10 h11 hb
  obtain ⟨hI2, hJ2⟩ := U_integral h1 h2 h3 h22 h6 k hk m' a (-b) e00 e01 e10 e11 (neg_ne_zero.2 hb)
  have hsplit : F k m = fun z => U k m z + U k m' (dr • z) := by
    funext z
    have hd := dr_smul z
    have hF : F k m z = F k m' (dr • z) := by rw [← F_conj h2, hmm]
    simp only [U]
    rcases lt_or_gt_of_ne z.2 with hz | hz
    · have : 0 < (dr • z).1.im := by rw [hd, Complex.neg_im]; linarith
      rw [if_neg (not_lt.2 hz.le), if_pos this, hF, zero_add]
    · have : ¬ 0 < (dr • z).1.im := by rw [hd, Complex.neg_im]; linarith
      rw [if_pos hz, if_neg this, add_zero]
  obtain ⟨hc1, hc2⟩ := comp_smul h1 dr (U k m')
  rw [hsplit]
  refine ⟨hI1.add (hc1.2 hI2), ?_⟩
  rw [integral_add hI1 (hc1.2 hI2), hc2, hJ1, hJ2]
end UpperTheory.Esk.RadialIntegralLemmas
