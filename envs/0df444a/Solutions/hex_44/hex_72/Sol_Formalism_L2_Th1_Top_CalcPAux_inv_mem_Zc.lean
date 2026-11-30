-- Prove2me | solution 1 for Formalism.L2.Th1.Top.CalcPAux.inv_mem_Zc
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T19:06:59.558125+00:00
-- url     : https://prove2.me/submissions/17e22da5-8158-485e-8694-3f33b9ca0a5c

import Definitions.hex_45.hex_93.Def_Formalism_LocalToGlobal_TorsionIntegrality_UniformGaussModels_PairsK
import Definitions.hex_13.hex_57.Def_Formalism_LocalToGlobal_TorsionIntegrality_UniformGaussModels_OrthogonalGaussModels_NormLeOneOfQuad
import Definitions.hex_65.hex_2e.Def_Formalism_LocalToGlobal_TorsionIntegrality_SecondCoefficientNorms_CurveJetsUnitBall
import Definitions.hex_33.hex_4f.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussSumParity_KummerThetaLogarithms_SqrtInUnramifiedCompletion
import Definitions.hex_06.hex_7d.Def_Formalism_LocalToGlobal_TorsionIntegrality_UniformGaussModels_OrthogonalGaussModels_NeZeroOfNorm
import Theorems.hex_67.hex_7b.Thm_Formalism_L2_Th1_Top_CalcPAux_isClosed_Zc
import Theorems.hex_79.hex_6b.Thm_Formalism_L2_Th1_Top_CalcPAux_mem_Zc_iff
import Theorems.hex_1d.hex_77.Thm_Formalism_L2_Th1_Top_CalcPAux_ne_zero_of_norm
import Theorems.hex_4f.hex_59.Thm_Formalism_L2_Th1_Top_CalcPAux_inv_int_mem
import Theorems.hex_a5.hex_83.Thm_Formalism_L2_Th1_D_GaussNormEstimates_normZ_le
import Theorems.hex_11.hex_fc.Thm_Formalism_L2_Th1_D_GaussNormEstimates_normZ_lt
import Theorems.hex_04.hex_ff.Thm_Formalism_L2_Th1_D_GaussNormEstimates_normZ_one
import Theorems.hex_07.hex_54.Thm_Formalism_L2_Th1_D_GaussNormEstimates_norm_one_of_close


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Formalism Formalism.L2 Formalism.L2.Th1 Formalism.L2.Th1.Top
open Formalism.L2.Th1.CM (HasCMBy omegaK)
open Formalism.L2.Th1.E (IntCurve curveL)
open Formalism.L2.Th1.A (logSer expSer wpReg)
open Formalism.L2.Th1.D (normInt)
open Formalism.L2.Th1.D.GaussNormEstimates (normZ_lt normZ_one normZ_le norm_one_of_close)
open Formalism.G (unitBall)
open Formalism.L2.Th1.Top.CalcPAux
variable {p : ℕ} [Fact p.Prime]
namespace Formalism.L2.Th1.Top.CalcPAux
theorem _root_.solution {c : ℂ_[p]} (hc : c ∈ Zc p) (h1 : ‖c‖ = 1) : c⁻¹ ∈ Zc p := by
  have hc0 := ne_zero_of_norm h1
  have hcl : c⁻¹ ∈ closure (Zc p : Set ℂ_[p]) := by
    rw [Metric.mem_closure_iff]
    intro ε hε
    obtain ⟨_, ⟨k, rfl⟩, hk⟩ := (Metric.mem_closure_iff.1 (mem_Zc_iff.1 hc)) (min ε 1)
      (lt_min hε one_pos)
    rw [dist_eq_norm] at hk
    have hk' : ‖(k : ℂ_[p]) - c‖ < 1 := by
      rw [norm_sub_rev]
      exact hk.trans_le (min_le_right _ _)
    have hk1 : ‖(k : ℂ_[p])‖ = 1 := norm_one_of_close hk' h1
    have hk0 := ne_zero_of_norm hk1
    have hpk : ¬ (p : ℤ) ∣ k := fun h => (normZ_lt.2 h).ne hk1
    refine ⟨_, inv_int_mem hpk, ?_⟩
    have e : c⁻¹ - (k : ℂ_[p])⁻¹ = c⁻¹ * (k : ℂ_[p])⁻¹ * ((k : ℂ_[p]) - c) := by
      field_simp
    rw [dist_eq_norm, e, norm_mul, norm_mul, norm_inv, norm_inv, h1, hk1, inv_one, one_mul, one_mul,
      norm_sub_rev]
    exact hk.trans_le (min_le_left _ _)
  rwa [isClosed_Zc.closure_eq] at hcl
end Formalism.L2.Th1.Top.CalcPAux
