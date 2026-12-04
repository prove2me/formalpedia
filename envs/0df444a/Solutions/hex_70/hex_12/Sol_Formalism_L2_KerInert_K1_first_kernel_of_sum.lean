-- Prove2me | solution 1 for Formalism.L2.KerInert.K1.first_kernel_of_sum
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T17:33:48.481377+00:00
-- url     : https://prove2.me/submissions/1b70845d-37c4-4f6c-8a7a-a909e400af85

import Definitions.hex_8d.hex_42.Def_Formalism_LocalToGlobal_InertKernelTheory_FirstKernelGeneratorOfOrthogonal
import Definitions.hex_5e.hex_cf.Def_Formalism_GL3MeanSquares_HookFormulaTorsion_ExpSeries
import Definitions.hex_dd.hex_44.Def_Formalism_LocalToGlobal_TorsionIntegrality_UniformGaussModels_OneLetterGaussSharpTranslateHolds
import Definitions.hex_18.hex_b7.Def_Formalism_ThetaLogCoordinates_UniformThetaSubstitution_FinalS
import Definitions.hex_d2.hex_fe.Def_Formalism_ThetaLogCoordinates_UniformThetaSubstitution_FrobeniusLiftNorms_LogarithmEquivalence
import Definitions.hex_49.hex_60.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussSumParity_BiextensionHypothesesOfLevelOne
import Definitions.hex_b9.hex_9c.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_ConstantCoeffFormalSum
import Theorems.hex_a2.hex_48.Thm_Formalism_L2_KerInert_K1_expS_neg_mul
import Theorems.hex_06.hex_a8.Thm_P2M_Formalism_L2_KerInert_K1_simeq_refl__fef3435b132c
import Theorems.hex_f0.hex_2d.Thm_Formalism_L2_KerInert_K1_cc_be
import Theorems.hex_7d.hex_da.Thm_Formalism_L2_KerInert_K1_cc_sumBe
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_62.hex_a1.Thm_Formalism_L2_Th1_A_IsDer_map_mul
import Theorems.hex_d1.hex_bd.Thm_Formalism_L2_Th1_A_IsDer_map_one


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
theorem _root_.solution : FirstKernelGeneratorOfSum := by
  intro p _ ι _ K1 _ _ R1 be Th hB hE hI
  have h0 := cc_sumBe (ι := ι) (cc_be hB)
  refine ⟨sumBe p be, Th * MvPowerSeries.map (algebraMap (K0 p) K1) (expS p (sumBe p be)), ?_, hI, hE, hB,
    simeq_refl' _⟩
  rw [mul_left_comm, ← map_mul, expS_neg_mul _ h0, map_one, mul_one]
end Formalism.L2.KerInert.K1
