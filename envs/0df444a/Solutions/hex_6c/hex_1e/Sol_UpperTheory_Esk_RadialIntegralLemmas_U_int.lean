-- Prove2me | solution 1 for UpperTheory.Esk.RadialIntegralLemmas.U_int
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T15:13:20.296142+00:00
-- url     : https://prove2.me/submissions/2beb6fa2-5a4a-4d0b-8e1b-e873b5e8d5e7

import Definitions.hex_88.hex_52.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_TorusKernels_ConjNeOne
import Definitions.hex_6f.hex_85.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_TorusKernels_RadialIntegralUnitCircleEq
import Definitions.hex_da.hex_6e.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_TorusKernels_ExistsFix
import Definitions.hex_3f.hex_73.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_TorusKernels_DualNumberUnitMulDecomposition
import Theorems.hex_fb.hex_3c.Thm_UpperTheory_Esk_RadialIntegralLemmas_F_cont
import Theorems.hex_c2.hex_e9.Thm_UpperTheory_Esk_RadialIntegralLemmas_F_norm
import Theorems.hex_2a.hex_ca.Thm_UpperTheory_Esk_RadialIntegralLemmas_meas_upper
import Theorems.hex_74.hex_bf.Thm_UpperTheory_Esk_RadialIntegralLemmas_kap_rot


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
theorem _root_.solution (h1 : B1a) (h2 : B1b) (h3 : B1c) (h6 : B6) (k : ℕ) (hk : 4 ≤ k) (m : GL (Fin 2) ℝ) (a b : ℝ)
    (h00 : m 0 0 = a) (h01 : m 0 1 = b) (h10 : m 1 0 = -b) (h11 : m 1 1 = a) (hb : b ≠ 0) :
    Integrable (U k m) := by
  obtain ⟨C, hC⟩ := h6 k hk
  unfold B1c at h3
  have hkn : ∀ z w, 0 ≤ kap z w := fun z w => (h3.1 z w).1
  have hkc : Continuous (fun w : P => kap iP w) :=
    h3.2.2.2.2.1.comp (continuous_const.prodMk continuous_id)
  have hint : Integrable (fun w : P => kap iP w ^ ((k : ℝ) / 2)) := by
    refine ⟨(hkc.rpow_const (fun _ => Or.inr (by positivity))).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ (fun w => Real.rpow_nonneg (hkn _ _) _))]
    exact lt_of_le_of_lt (hC iP).1 ENNReal.coe_lt_top
  set K : ℝ := ((k : ℝ) - 1) / (4 * Real.pi) * ((a ^ 2 + b ^ 2) / b ^ 2) ^ ((k : ℝ) / 2)
  have hc0 : 0 ≤ ((k : ℝ) - 1) / (4 * Real.pi) := by
    have : (1 : ℝ) ≤ k := by exact_mod_cast (by omega : 1 ≤ k)
    have := Real.pi_pos
    apply div_nonneg <;> linarith
  refine (hint.const_mul K).mono' ?_ (ae_of_all _ (fun z => ?_))
  · exact (Measurable.ite meas_upper (F_cont h1 h2 k m).measurable measurable_const).aestronglyMeasurable
  · simp only [U]
    split_ifs with hz
    · rw [F_norm h2 k (by omega) m z, mul_assoc]
      apply mul_le_mul_of_nonneg_left _ hc0
      rw [← Real.mul_rpow (by positivity) (hkn _ _)]
      exact Real.rpow_le_rpow (hkn _ _) (kap_rot m a b h00 h01 h10 h11 hb z hz) (by positivity)
    · rw [norm_zero]
      have : 0 ≤ ((a ^ 2 + b ^ 2) / b ^ 2) ^ ((k : ℝ) / 2) := Real.rpow_nonneg (by positivity) _
      exact mul_nonneg (mul_nonneg hc0 this) (Real.rpow_nonneg (hkn _ _) _)
end UpperTheory.Esk.RadialIntegralLemmas
