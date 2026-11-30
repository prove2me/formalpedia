-- Prove2me | solution 1 for Formalism.L2.Th1.Top.CalcPAux.norm_of_unit
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T19:07:01.557021+00:00
-- url     : https://prove2.me/submissions/0c336c16-4f82-4503-8e1c-45c777b93e08

import Definitions.hex_45.hex_93.Def_Formalism_LocalToGlobal_TorsionIntegrality_UniformGaussModels_PairsK
import Definitions.hex_13.hex_57.Def_Formalism_LocalToGlobal_TorsionIntegrality_UniformGaussModels_OrthogonalGaussModels_NormLeOneOfQuad
import Definitions.hex_65.hex_2e.Def_Formalism_LocalToGlobal_TorsionIntegrality_SecondCoefficientNorms_CurveJetsUnitBall
import Definitions.hex_33.hex_4f.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussSumParity_KummerThetaLogarithms_SqrtInUnramifiedCompletion
import Definitions.hex_06.hex_7d.Def_Formalism_LocalToGlobal_TorsionIntegrality_UniformGaussModels_OrthogonalGaussModels_NeZeroOfNorm
import Theorems.hex_49.hex_27.Thm_Formalism_L2_Th1_Top_CalcPAux_norm_le
import Theorems.hex_42.hex_29.Thm_Formalism_ELL_FormalGroupQuadraticJets_hv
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
variable (dK : ℕ) (ι : ℂ ≃+* ℂ_[p])
variable {dK}
namespace Formalism.L2.Th1.Top.CalcPAux
theorem _root_.solution (hmod : dK % 4 = 3) (u : (OO ι hmod)ˣ) :
    ‖(u : OO ι hmod).1.1‖ = 1 ∧ ‖(u : OO ι hmod).1.2‖ = 1 := by
  have h : (u : OO ι hmod).1 * ((u⁻¹ : (OO ι hmod)ˣ) : OO ι hmod).1 = 1 :=
    congrArg Subtype.val u.mul_inv
  have hu := norm_le ι hmod (u : OO ι hmod).2
  have hv := norm_le ι hmod ((u⁻¹ : (OO ι hmod)ˣ) : OO ι hmod).2
  have aux : ∀ x y : ℂ_[p], ‖x‖ ≤ 1 → ‖y‖ ≤ 1 → x * y = 1 → ‖x‖ = 1 := by
    intro x y hx hy hxy
    refine le_antisymm hx ?_
    have h3 : ‖x‖ * ‖y‖ = 1 := by rw [← norm_mul, hxy, norm_one]
    calc (1 : ℝ) = ‖x‖ * ‖y‖ := h3.symm
      _ ≤ ‖x‖ * 1 := mul_le_mul_of_nonneg_left hy (norm_nonneg x)
      _ = ‖x‖ := mul_one _
  exact ⟨aux _ _ hu.1 hv.1 (congrArg Prod.fst h), aux _ _ hu.2 hv.2 (congrArg Prod.snd h)⟩
end Formalism.L2.Th1.Top.CalcPAux
