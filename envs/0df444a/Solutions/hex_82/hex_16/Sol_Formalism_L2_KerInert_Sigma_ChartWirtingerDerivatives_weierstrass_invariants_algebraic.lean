-- Prove2me | solution 1 for Formalism.L2.KerInert.Sigma.ChartWirtingerDerivatives.weierstrass_invariants_algebraic
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T14:48:55.413279+00:00
-- url     : https://prove2.me/submissions/b99da802-d5cc-49a5-8949-adc53fce572e

import Mathlib
import Definitions.hex_ce.hex_ff.Def_Formalism_LocalToGlobal_InertKernelTheory_DefsSigma
import Definitions.hex_a0.hex_54.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_CubicFields_PeriodRelations_ConjCls
import Definitions.hex_a2.hex_1f.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_CubicFields_WeierstrassUniqueness_ExistsPeriodPairOfIsLat
import Definitions.hex_7b.hex_6d.Def_Formalism_LocalToGlobal_TorsionIntegrality_ComplexLatticeClosure_LamConjTheta0
import Definitions.hex_f5.hex_3a.Def_Formalism_LocalToGlobal_TorsionIntegrality_CMGoodModels_CmAll
import Definitions.hex_12.hex_f5.Def_Formalism_LocalToGlobal_TorsionIntegrality_SecondCoefficientNorms_BinomialSeriesCoefficients_CoeffPowEqZeroOfCc
import Definitions.hex_57.hex_8e.Def_Formalism_LocalToGlobal_TorsionIntegrality_EisensteinTranslationProducts_EisensteinRecursion
import Definitions.hex_83.hex_f9.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_FourthTensorThetaEqKernel
import Definitions.hex_b4.hex_e8.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_SigmaAlg
import Theorems.hex_2a.hex_b9.Thm_Formalism_L2_KerInert_Sigma_ChartWirtingerDerivatives_qbar_iff
import Theorems.hex_df.hex_6b.Thm_Formalism_L2_KerInert_Sigma_ChartWirtingerDerivatives_qbar_of_pow
import Theorems.hex_0d.hex_47.Thm_Formalism_L2_KerInert_Sigma_ChartWirtingerDerivatives_nat_mem
import Theorems.hex_1c.hex_9a.Thm_Formalism_L2_KerInert_Sigma_ChartWirtingerDerivatives_d_sq
import Theorems.hex_55.hex_6e.Thm_Formalism_L2_KerInert_Sigma_ChartWirtingerDerivatives_host_imagQuadratic_discriminant_mod_four
import Theorems.hex_b4.hex_9b.Thm_Formalism_L2_KerInert_Sigma_ChartWirtingerDerivatives_hasCMBy_curve
import Theorems.hex_73.hex_5f.Thm_Formalism_L2_KerInert_Sigma_ChartWirtingerDerivatives_disc_curve
import Theorems.hex_65.hex_c7.Thm_Formalism_L2_Th1_CM_cm1
import Theorems.hex_0d.hex_df.Thm_Formalism_LT_TorsProof_one_mem
import Theorems.hex_e4.hex_bb.Thm_ReciprocityTheory_ChartRestriction_L1_cm1


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.KerInert Formalism.L2.KerInert.Sigma
open Formalism.L2.KerInert.Sigma.ChartWirtingerDerivatives
open NumberField Formalism.BasicNotions
namespace Formalism.L2.KerInert.Sigma.ChartWirtingerDerivatives
theorem _root_.solution : InvAlg := by
  intro D cc δ hcc hδ L hL
  have hdisc := disc_curve D cc δ hcc hδ L hL
  have hcm := hasCMBy_curve D cc δ hcc hδ L hL
  have hj : IsIntegral ℤ (Formalism.L2.Th1.CM.jInv L) := Formalism.L2.Th1.CM.cm1 D.host.d L (d_sq D) (host_imagQuadratic_discriminant_mod_four D) hcm
  have hjQ : Formalism.L2.Th1.CM.jInv L ∈ Formalism.MainNotions.TaylorLogMetric.Qbar :=
    (qbar_iff _).2 (hj.tower_top (A := ℚ)).isAlgebraic
  have hg2c : L.g₂ ^ 3 = Formalism.L2.Th1.CM.jInv L / 1728 := by
    unfold Formalism.L2.Th1.CM.jInv; rw [hdisc]; ring
  have h2 : L.g₂ ∈ Formalism.MainNotions.TaylorLogMetric.Qbar := by
    refine qbar_of_pow (n := 3) (by norm_num) ?_
    rw [hg2c]; exact div_mem hjQ (nat_mem 1728)
  have h3sq : L.g₃ ^ 2 = (L.g₂ ^ 3 - 1) / 27 := by rw [← hdisc]; ring
  have h3 : L.g₃ ∈ Formalism.MainNotions.TaylorLogMetric.Qbar := by
    refine qbar_of_pow (n := 2) (by norm_num) ?_
    rw [h3sq]
    exact div_mem (sub_mem (pow_mem h2 3) (one_mem _)) (nat_mem 27)
  exact ⟨h2, h3⟩
end Formalism.L2.KerInert.Sigma.ChartWirtingerDerivatives
