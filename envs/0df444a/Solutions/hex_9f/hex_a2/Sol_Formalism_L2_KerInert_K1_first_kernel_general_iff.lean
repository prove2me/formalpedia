-- Prove2me | solution 1 for Formalism.L2.KerInert.K1.first_kernel_general_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T20:21:29.684022+00:00
-- url     : https://prove2.me/submissions/8008594f-7967-41b9-b595-ca3d3b24eb8f

import Definitions.hex_8d.hex_42.Def_Formalism_LocalToGlobal_InertKernelTheory_FirstKernelGeneratorOfOrthogonal
import Definitions.hex_5e.hex_cf.Def_Formalism_GL3MeanSquares_HookFormulaTorsion_ExpSeries
import Definitions.hex_dd.hex_44.Def_Formalism_LocalToGlobal_TorsionIntegrality_UniformGaussModels_OneLetterGaussSharpTranslateHolds
import Definitions.hex_18.hex_b7.Def_Formalism_ThetaLogCoordinates_UniformThetaSubstitution_FinalS
import Definitions.hex_d2.hex_fe.Def_Formalism_ThetaLogCoordinates_UniformThetaSubstitution_FrobeniusLiftNorms_LogarithmEquivalence
import Definitions.hex_49.hex_60.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussSumParity_BiextensionHypothesesOfLevelOne
import Definitions.hex_b9.hex_9c.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_ConstantCoeffFormalSum
import Theorems.hex_f9.hex_46.Thm_P2M_Formalism_L2_KerInert_K1_expS_add__eb5cad2061fa
import Theorems.hex_f0.hex_2d.Thm_Formalism_L2_KerInert_K1_cc_be
import Theorems.hex_7d.hex_da.Thm_Formalism_L2_KerInert_K1_cc_sumBe
import Theorems.hex_70.hex_12.Thm_Formalism_L2_KerInert_K1_first_kernel_of_sum
import Theorems.hex_2c.hex_6e.Thm_Formalism_L2_KerInert_K1_inParam_expS
import Theorems.hex_e2.hex_d1.Thm_Formalism_L2_KerInert_K1_simeq_iff_zero
import Theorems.hex_d1.hex_c7.Thm_Formalism_L2_KerInert_K1_z_neg
import Theorems.hex_e3.hex_68.Thm_Formalism_L2_KerInert_K1_sum_beta_even
import Theorems.hex_7f.hex_3c.Thm_Formalism_L2_KerInert_K1_intR_mul
import Theorems.hex_a6.hex_cb.Thm_Formalism_L2_KerInert_K1_inParamK_map
import Theorems.hex_ae.hex_e0.Thm_Formalism_L2_KerInert_K1_inParamK_mul
import Theorems.hex_da.hex_91.Thm_Formalism_ELL_FormalGroupPointsTorsion_key
import Theorems.hex_42.hex_29.Thm_Formalism_ELL_FormalGroupQuadraticJets_hv
import Theorems.hex_ed.hex_1e.Thm_Formalism_FG_FormalGroupCoefficients_key
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_61.hex_57.Thm_Formalism_G0_AllButLESmithP_key
import Theorems.hex_89.hex_2b.Thm_Formalism_G0_TopsConditionalProbabilityWindows_key
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_08.hex_cd.Thm_Formalism_L2_Th1_A_IsDer_map_add
import Theorems.hex_62.hex_a1.Thm_Formalism_L2_Th1_A_IsDer_map_mul
import Theorems.hex_f2.hex_62.Thm_Formalism_L2_Th1_A_IsDer_map_neg
import Theorems.hex_d1.hex_bd.Thm_Formalism_L2_Th1_A_IsDer_map_one
import Theorems.hex_a5.hex_de.Thm_Formalism_L2_Th1_A_IsDer_map_sub
import Theorems.hex_94.hex_ac.Thm_Formalism_L2_Th1_B_Jets_key
import Theorems.hex_48.hex_e5.Thm_Formalism_L2_Th1_F_LegendreModelEllipticTorsion_key
import Theorems.hex_86.hex_18.Thm_Formalism_LT_InvIntP_key


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.KerInert Formalism.L2.KerInert.K1
open Formalism.MainNotions.FormalGroupSystem
variable {p : ℕ} [Fact p.Prime]
namespace Formalism.L2.KerInert.K1
theorem _root_.solution : FirstKernelGeneratorIff := by
  intro p _ hp ι _ K1 _ _ R1 hW be Th
  refine ⟨fun h => ?_, fun h => first_kernel_of_sum p ι K1 R1 be Th h.1 h.2.1 h.2.2⟩
  obtain ⟨Ph, U, hTh, hU, -, hB, hPS⟩ := h
  change Simeq p Ph (sumBe p be) at hPS
  refine ⟨hB, sum_beta_even p hp ι be hB, ?_⟩
  have hS0 : MvPowerSeries.constantCoeff (sumBe p be : MvPowerSeries (ι ⊕ ι) (K0 p)) = 0 := cc_sumBe (cc_be hB)
  have hP0 : MvPowerSeries.constantCoeff Ph = 0 := by
    have := hPS.1
    rwa [map_sub, hS0, sub_zero] at this
  have hz := z_neg ((simeq_iff_zero Ph _).1 hPS)
  obtain ⟨-, v, -, hv⟩ := hz
  rw [sub_zero, neg_sub] at hv
  have hD0 : MvPowerSeries.constantCoeff (sumBe p be - Ph : MvPowerSeries (ι ⊕ ι) (K0 p)) = 0 := by
    rw [map_sub, hS0, hP0, sub_zero]
  have key : Th * MvPowerSeries.map (algebraMap (K0 p) K1) (expS p (sumBe p be)) =
      U * MvPowerSeries.map (algebraMap (K0 p) K1) (expS p (sumBe p be - Ph)) := by
    rw [hTh, sub_eq_add_neg, expS_add' _ _ hS0 (by rw [map_neg, hP0, neg_zero]), map_mul]
    ring
  rw [key, inParamK_mul, inParamK_map, inParam_expS _ hD0, hv]
  refine intR_mul hU fun n => ?_
  rw [MvPowerSeries.coeff_map, ← map_one (MvPowerSeries.map (algebraMap (WW p) (K0 p))), ← map_add,
    MvPowerSeries.coeff_map]
  exact hW _
end Formalism.L2.KerInert.K1
