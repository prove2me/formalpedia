-- Prove2me | solution 1 for Formalism.L2.AlgTh.unit_kernel_integral_coords
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-02T14:49:44.28926+00:00
-- url     : https://prove2.me/submissions/4cfcf24a-0d2a-4df3-b6f6-7141b6826620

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
import Theorems.hex_83.hex_43.Thm_Formalism_L2_AlgTh_UnitKernelIntegral_two_units3
import Theorems.hex_9b.hex_9e.Thm_Formalism_L2_AlgTh_UnitKernelIntegral_calcGen
import Theorems.hex_3d.hex_f7.Thm_Formalism_L2_AlgTh_UnitKernelIntegral_split_w
import Theorems.hex_2a.hex_c6.Thm_Formalism_L2_AlgTh_UnitKernelIntegral_main_case
import Theorems.hex_8b.hex_0a.Thm_Formalism_ELL_FormalGroupPointsTorsion_two_le
import Theorems.hex_51.hex_40.Thm_Formalism_L2_Th1_D_BrC_two_units
import Theorems.hex_30.hex_c7.Thm_Formalism_L2_Th1_E_kernelPtInt
import Theorems.hex_0f.hex_31.Thm_Formalism_L2_Th1_Top_CalcPAux_em_mem
import Theorems.hex_93.hex_b3.Thm_Formalism_L2_Th1_Top_CalcPAux_two_units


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
open Formalism Formalism.L2 Formalism.L2.AlgTh
open UnitKernelIntegral Formalism.L2.Th1.Top.CalcPAux
open Formalism.L2.Th1.CM (omegaK)
open Formalism.L2.Th1.D (normInt)
namespace Formalism.L2.AlgTh
theorem _root_.solution : UnitKerInt := by
  intro dK L _hsq hmod hcm p _ ι hp2 hpd hW α t hαQ hα1 hαt ht
  obtain ⟨m, n, rfl⟩ := hαQ
  by_cases hN : (p : ℤ) ∣ normInt dK m n
  swap
  · exact Formalism.L2.Th1.E.kernelPtInt dK L hmod hcm p ι hW m n t hαt hN ht
  have hmem : (ι ((m : ℂ) + (n : ℂ) * omegaK dK), ι ((m : ℂ) + (n : ℂ) * (1 - omegaK dK))) ∈ OO ι hmod :=
    em_mem ι hmod (m, n)
  have htwo : ∀ β : OO ι hmod, ∃ u v : (OO ι hmod)ˣ, β = u + v := by
    by_cases h5 : 5 ≤ p
    · exact two_units ι hmod h5
    · have hpr : p.Prime := Fact.out
      have hp3 : p = 3 := by
        have h2 := hpr.two_le
        rcases (by omega : p = 2 ∨ p = 3 ∨ p = 4) with h | h | h
        · exact absurd h hp2
        · exact h
        · exfalso
          rw [h] at hpr
          norm_num at hpr
      exact two_units3 ι hmod hp3 (split_w ι hmod hp3 hpd hN hα1)
  exact main_case ι L hmod hcm hW m n hα1 (calcGen ι L hmod hcm hp2 hW htwo _ _ hmem) t hαt ht
end Formalism.L2.AlgTh
