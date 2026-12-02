-- Prove2me | solution 1 for Formalism.L2.AlgTh.UnitKernelIntegral.gauss_roots
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-02T09:41:47.49315+00:00
-- url     : https://prove2.me/submissions/bf68dd6f-c6e8-490d-b7ba-b97d03498146

import Definitions.hex_a8.hex_0c.Def_Formalism_LocalToGlobal_AlgebraicTheory_StatementB
import Definitions.hex_06.hex_7d.Def_Formalism_LocalToGlobal_TorsionIntegrality_UniformGaussModels_OrthogonalGaussModels_NeZeroOfNorm
import Definitions.hex_b3.hex_02.Def_Formalism_LocalToGlobal_TorsionIntegrality_SecondCoefficientNorms_SecondCoeffConsistency
import Definitions.hex_8c.hex_94.Def_Formalism_LocalToGlobal_TorsionIntegrality_SecondCoefficientNorms_FirstLevelFromUniversalLaw
import Definitions.hex_f7.hex_b3.Def_Formalism_LocalToGlobal_TorsionIntegrality_SecondCoefficientNorms_CurveSecondLogDerivative
import Definitions.hex_65.hex_2e.Def_Formalism_LocalToGlobal_TorsionIntegrality_SecondCoefficientNorms_CurveJetsUnitBall
import Definitions.hex_8e.hex_42.Def_Formalism_LocalToGlobal_TorsionIntegrality_TorsionTranslationPowers_FacShapeZero
import Definitions.hex_23.hex_75.Def_Formalism_LocalToGlobal_TorsionIntegrality_TorsionTranslationPowers_AnalyticTransOfAdd
import Definitions.hex_10.hex_93.Def_Formalism_LocalToGlobal_TorsionIntegrality_EisensteinTranslationProducts_IsogenyFormulaInstance
import Definitions.hex_b4.hex_57.Def_Formalism_LocalToGlobal_TorsionIntegrality_EisensteinTranslationProducts_HasCMByStable
import Definitions.hex_57.hex_8e.Def_Formalism_LocalToGlobal_TorsionIntegrality_EisensteinTranslationProducts_EisensteinRecursion
import Definitions.hex_90.hex_24.Def_Formalism_LocalToGlobal_AlgebraicTheory_AlgebraicTheoryProofs_UnitKer
import Theorems.hex_12.hex_96.Thm_Formalism_L2_AlgTh_UnitKernelIntegral_norm_sub_le_one
import Theorems.hex_32.hex_7b.Thm_Formalism_L2_AlgTh_UnitKernelIntegral_gaussOne_one
import Theorems.hex_a6.hex_ad.Thm_Formalism_L2_AlgTh_UnitKernelIntegral_coeff_factor
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_5a.hex_aa.Thm_Formalism_InvariantFactorPaths_G7_LemTwo_norm_sub_le_one
import Theorems.hex_62.hex_a1.Thm_Formalism_L2_Th1_A_IsDer_map_mul
import Theorems.hex_d1.hex_bd.Thm_Formalism_L2_Th1_A_IsDer_map_one
import Theorems.hex_8b.hex_3b.Thm_Formalism_L2_Th1_A_IsDer_toDerivation_apply
import Theorems.hex_d6.hex_24.Thm_Formalism_L2_Th1_A_dLDR_apply
import Theorems.hex_34.hex_e9.Thm_Formalism_L2_Th1_A_dLD_apply
import Theorems.hex_80.hex_97.Thm_Formalism_L2_Th1_B_Crv_norm_sub_le_one
import Theorems.hex_a5.hex_83.Thm_Formalism_L2_Th1_D_GaussNormEstimates_normZ_le
import Theorems.hex_11.hex_fc.Thm_Formalism_L2_Th1_D_GaussNormEstimates_normZ_lt
import Theorems.hex_04.hex_ff.Thm_Formalism_L2_Th1_D_GaussNormEstimates_normZ_one
import Theorems.hex_07.hex_54.Thm_Formalism_L2_Th1_D_GaussNormEstimates_norm_one_of_close
import Theorems.hex_7c.hex_07.Thm_Formalism_L2_Th1_E_Ser_gaussMul
import Theorems.hex_da.hex_da.Thm_Formalism_L2_Th1_E_gaussMul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.L2.Th1.A.IsDer.toDerivation_apply
attribute [local simp] Formalism.L2.Th1.A.dLDR_apply
attribute [local simp] Formalism.L2.Th1.A.dLD_apply



set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Formalism Formalism.L2 Formalism.L2.AlgTh
open Formalism.L2.AlgTh.UnitKernelIntegral
open PowerSeries
open Formalism.L2.Th1.CM (HasCMBy omegaK)
open Formalism.L2.Th1.E (IntCurve curveL ptOf px py GaussOne IntS)
open Formalism.L2.Th1.A (logSer expSer wpReg xS)
open Formalism.L2.Th1.C (IntPS IntMv LG Cong mvExp mulBy EndInt PhNormAt IsEndoZ)
open Formalism.L2.Th1.D (normInt)
open Formalism.L2.Th1.D.GaussNormEstimates (normZ_lt normZ_one normZ_le norm_one_of_close)
open Formalism.L2.Th1.Top.CalcPAux
open Formalism.G (unitBall)
variable {K : Type} [NormedField K] [IsUltrametricDist K]
namespace Formalism.L2.AlgTh.UnitKernelIntegral
theorem _root_.solution {ι : Type} [Fintype ι] (A : PowerSeries K) (hA0 : constantCoeff A = 1)
    (hA : ∀ n, ‖coeff n A‖ ≤ 1) (c : ι → K)
    (hF : ∀ n, ‖coeff n (∏ P, (A - C (c P) * X ^ 2))‖ ≤ 1) : ∀ P, ‖c P‖ ≤ 1 := by
  classical
  set d : ι → K := fun P => if ‖c P‖ ≤ 1 then 1 else c P with hd
  have hd1 : ∀ P, 1 ≤ ‖d P‖ := by
    intro P
    simp only [hd]
    split_ifs with h
    · simp
    · exact (not_le.1 h).le
  have hd0 : ∀ P, d P ≠ 0 := by
    intro P h
    have := hd1 P
    rw [h, norm_zero] at this
    linarith
  set g : ι → PowerSeries K := fun P => C (d P)⁻¹ * (A - C (c P) * X ^ 2) with hg
  have hgc : ∀ P n, coeff n (g P) = (d P)⁻¹ * (coeff n A - if n = 2 then c P else 0) := by
    intro P n
    simp only [hg]
    rw [coeff_C_mul, coeff_factor]
  have hG1 : ∀ P, GaussOne (g P) := by
    intro P
    by_cases h : ‖c P‖ ≤ 1
    · have hdP : d P = 1 := by simp only [hd]; rw [if_pos h]
      refine ⟨fun n => ?_, 0, ?_⟩
      · rw [hgc, hdP, inv_one, one_mul]
        apply norm_sub_le_one (hA n)
        split_ifs
        · exact h
        · simp
      · rw [hgc, hdP, inv_one, one_mul, if_neg (by norm_num), sub_zero, coeff_zero_eq_constantCoeff_apply, hA0,
          norm_one]
    · have hdP : d P = c P := by simp only [hd]; rw [if_neg h]
      have hc1 : 1 < ‖c P‖ := not_le.1 h
      have hc0 : c P ≠ 0 := by
        intro h0
        rw [h0, norm_zero] at hc1
        linarith
      have hci : ‖(c P)⁻¹‖ < 1 := by
        rw [norm_inv]
        exact inv_lt_one_of_one_lt₀ hc1
      have hsmall : ∀ n, ‖(c P)⁻¹ * coeff n A‖ < 1 := by
        intro n
        rw [norm_mul]
        calc ‖(c P)⁻¹‖ * ‖coeff n A‖ ≤ ‖(c P)⁻¹‖ * 1 :=
              mul_le_mul_of_nonneg_left (hA n) (norm_nonneg _)
          _ < 1 := by rw [mul_one]; exact hci
      have e : ∀ n, coeff n (g P) = (c P)⁻¹ * coeff n A - if n = 2 then 1 else 0 := by
        intro n
        rw [hgc, hdP, mul_sub]
        split_ifs
        · rw [inv_mul_cancel₀ hc0]
        · rw [mul_zero]
      refine ⟨fun n => ?_, 2, ?_⟩
      · rw [e]
        apply norm_sub_le_one (hsmall n).le
        split_ifs <;> simp
      · rw [e, if_pos rfl]
        apply norm_one_of_close (b := -1)
        · rw [sub_neg_eq_add, sub_add_cancel]
          exact hsmall 2
        · simp
  have hfac : ∏ P, (A - C (c P) * X ^ 2) = C (∏ P, d P) * ∏ P, g P := by
    rw [map_prod, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun P _ => ?_
    simp only [hg]
    rw [← mul_assoc, ← map_mul, mul_inv_cancel₀ (hd0 P), map_one, one_mul]
  have hG : GaussOne (∏ P, g P) :=
    Finset.prod_induction _ GaussOne (fun f g hf hg => Formalism.L2.Th1.E.gaussMul K f g hf hg) gaussOne_one
      (fun P _ => hG1 P)
  obtain ⟨n, hn⟩ := hG.2
  have hc := hF n
  rw [hfac, coeff_C_mul, norm_mul, hn, mul_one, norm_prod] at hc
  intro P
  by_contra hP
  have hdP : d P = c P := by simp only [hd]; rw [if_neg hP]
  have hrest : (1 : ℝ) ≤ ∏ Q ∈ Finset.univ.erase P, ‖d Q‖ := by
    calc (1 : ℝ) = ∏ Q ∈ Finset.univ.erase P, (1 : ℝ) := by rw [Finset.prod_const_one]
      _ ≤ ∏ Q ∈ Finset.univ.erase P, ‖d Q‖ :=
        Finset.prod_le_prod (fun _ _ => zero_le_one) (fun Q _ => hd1 Q)
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ P), hdP] at hc
  have : ‖c P‖ * 1 ≤ ‖c P‖ * ∏ Q ∈ Finset.univ.erase P, ‖d Q‖ :=
    mul_le_mul_of_nonneg_left hrest (norm_nonneg _)
  linarith [not_le.1 hP]
end Formalism.L2.AlgTh.UnitKernelIntegral
