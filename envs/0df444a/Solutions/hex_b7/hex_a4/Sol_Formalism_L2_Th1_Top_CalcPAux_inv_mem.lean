-- Prove2me | solution 1 for Formalism.L2.Th1.Top.CalcPAux.inv_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T19:22:38.717147+00:00
-- url     : https://prove2.me/submissions/3895fd80-5aa3-49e6-9a77-da52ed2e9214

import Definitions.hex_45.hex_93.Def_Formalism_LocalToGlobal_TorsionIntegrality_UniformGaussModels_PairsK
import Definitions.hex_13.hex_57.Def_Formalism_LocalToGlobal_TorsionIntegrality_UniformGaussModels_OrthogonalGaussModels_NormLeOneOfQuad
import Definitions.hex_65.hex_2e.Def_Formalism_LocalToGlobal_TorsionIntegrality_SecondCoefficientNorms_CurveJetsUnitBall
import Definitions.hex_33.hex_4f.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussSumParity_KummerThetaLogarithms_SqrtInUnramifiedCompletion
import Definitions.hex_06.hex_7d.Def_Formalism_LocalToGlobal_TorsionIntegrality_UniformGaussModels_OrthogonalGaussModels_NeZeroOfNorm
import Theorems.hex_1d.hex_77.Thm_Formalism_L2_Th1_Top_CalcPAux_ne_zero_of_norm
import Theorems.hex_44.hex_72.Thm_Formalism_L2_Th1_Top_CalcPAux_inv_mem_Zc
import Theorems.hex_1f.hex_bf.Thm_Formalism_L2_Th1_Top_CalcPAux_prod_mem
import Theorems.hex_54.hex_81.Thm_Formalism_L2_Th1_Top_CalcPAux_diag_mem
import Theorems.hex_a5.hex_83.Thm_Formalism_L2_Th1_D_GaussNormEstimates_normZ_le
import Theorems.hex_11.hex_fc.Thm_Formalism_L2_Th1_D_GaussNormEstimates_normZ_lt
import Theorems.hex_04.hex_ff.Thm_Formalism_L2_Th1_D_GaussNormEstimates_normZ_one
import Theorems.hex_07.hex_54.Thm_Formalism_L2_Th1_D_GaussNormEstimates_norm_one_of_close
import Theorems.hex_bc.hex_d4.Thm_Formalism_L2_Th1_D_b0
import Theorems.hex_83.hex_d1.Thm_Formalism_L2_Th1_E_AnaSys_prod_mem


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
theorem _root_.solution (hmod : dK % 4 = 3) {z : ℂ_[p] × ℂ_[p]} (hz : z ∈ OO ι hmod) (h1 : ‖z.1‖ = 1)
    (h2 : ‖z.2‖ = 1) : (z.1⁻¹, z.2⁻¹) ∈ OO ι hmod := by
  have hc : ‖z.1 * z.2‖ = 1 := by rw [norm_mul, h1, h2, one_mul]
  have hi := diag_mem ι hmod (inv_mem_Zc (prod_mem ι hmod hz) hc)
  have e : (z.1⁻¹, z.2⁻¹) = z.swap * ((z.1 * z.2)⁻¹, (z.1 * z.2)⁻¹) := by
    have a0 := ne_zero_of_norm h1
    have b0 := ne_zero_of_norm h2
    refine Prod.ext ?_ ?_
    · show z.1⁻¹ = z.2 * (z.1 * z.2)⁻¹
      field_simp
    · show z.2⁻¹ = z.1 * (z.1 * z.2)⁻¹
      field_simp
  rw [e]
  exact (OO ι hmod).mul_mem (swap_mem ι hmod hz) hi
end Formalism.L2.Th1.Top.CalcPAux
