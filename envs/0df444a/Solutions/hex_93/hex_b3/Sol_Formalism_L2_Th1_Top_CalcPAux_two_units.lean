-- Prove2me | solution 1 for Formalism.L2.Th1.Top.CalcPAux.two_units
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T19:44:40.752018+00:00
-- url     : https://prove2.me/submissions/54d7a195-94d4-42a9-9abf-f87f57638410

import Definitions.hex_45.hex_93.Def_Formalism_LocalToGlobal_TorsionIntegrality_UniformGaussModels_PairsK
import Definitions.hex_13.hex_57.Def_Formalism_LocalToGlobal_TorsionIntegrality_UniformGaussModels_OrthogonalGaussModels_NormLeOneOfQuad
import Definitions.hex_65.hex_2e.Def_Formalism_LocalToGlobal_TorsionIntegrality_SecondCoefficientNorms_CurveJetsUnitBall
import Definitions.hex_33.hex_4f.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussSumParity_KummerThetaLogarithms_SqrtInUnramifiedCompletion
import Definitions.hex_06.hex_7d.Def_Formalism_LocalToGlobal_TorsionIntegrality_UniformGaussModels_OrthogonalGaussModels_NeZeroOfNorm
import Theorems.hex_1c.hex_6e.Thm_Formalism_L2_Th1_Top_CalcPAux_int_mem
import Theorems.hex_49.hex_27.Thm_Formalism_L2_Th1_Top_CalcPAux_norm_le
import Theorems.hex_54.hex_81.Thm_Formalism_L2_Th1_Top_CalcPAux_diag_mem
import Theorems.hex_37.hex_40.Thm_Formalism_L2_Th1_Top_CalcPAux_isUnit_of_norm
import Theorems.hex_ef.hex_19.Thm_Formalism_L2_Th1_Top_CalcPAux_exists_shift
import Theorems.hex_02.hex_ee.Thm_Formalism_ELL_FormalGroupQuadraticJets_hb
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
theorem _root_.solution (hmod : dK % 4 = 3) (h5 : 5 ≤ p) (α : OO ι hmod) :
    ∃ u v : (OO ι hmod)ˣ, α = u + v := by
  obtain ⟨ha, hb⟩ := norm_le ι hmod α.2
  obtain ⟨k, hk, hak, hbk⟩ := exists_shift h5 ha hb
  have hu : IsUnit (⟨((k : ℂ_[p]), (k : ℂ_[p])), diag_mem ι hmod (int_mem k)⟩ : OO ι hmod) :=
    isUnit_of_norm ι hmod _ hk hk
  have hv : IsUnit (α - ⟨((k : ℂ_[p]), (k : ℂ_[p])), diag_mem ι hmod (int_mem k)⟩ : OO ι hmod) :=
    isUnit_of_norm ι hmod _ hak hbk
  refine ⟨hu.unit, hv.unit, ?_⟩
  rw [IsUnit.unit_spec, IsUnit.unit_spec]
  ring
end Formalism.L2.Th1.Top.CalcPAux
