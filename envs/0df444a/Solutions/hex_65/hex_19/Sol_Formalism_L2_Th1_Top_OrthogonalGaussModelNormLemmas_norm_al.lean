-- Prove2me | solution 1 for Formalism.L2.Th1.Top.OrthogonalGaussModelNormLemmas.norm_al
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T19:18:32.909132+00:00
-- url     : https://prove2.me/submissions/e56297db-b3b5-4d1a-9918-165565552002

import Definitions.hex_1f.hex_4e.Def_Formalism_LocalToGlobal_TorsionIntegrality_UniformGaussModels_GoodModelAll
import Definitions.hex_8e.hex_9d.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussSumParity_KummerThetaLogarithms_SecondLogDerivativeUnique
import Definitions.hex_23.hex_75.Def_Formalism_LocalToGlobal_TorsionIntegrality_TorsionTranslationPowers_AnalyticTransOfAdd
import Definitions.hex_fe.hex_4d.Def_Formalism_LocalToGlobal_TorsionIntegrality_RamifiedCurveKernels_FinalA
import Definitions.hex_70.hex_f0.Def_Formalism_LocalToGlobal_TorsionIntegrality_RamifiedCurveKernels_FinalD
import Definitions.hex_13.hex_57.Def_Formalism_LocalToGlobal_TorsionIntegrality_UniformGaussModels_OrthogonalGaussModels_NormLeOneOfQuad
import Theorems.hex_9f.hex_f8.Thm_Formalism_L2_Th1_Top_OrthogonalGaussModelNormLemmas_norm_eq_one_of_quad
import Theorems.hex_b1.hex_9f.Thm_Formalism_L2_Th1_Top_OrthogonalGaussModelNormLemmas_norm_int
import Theorems.hex_5e.hex_fd.Thm_Formalism_L2_Th1_Top_OrthogonalGaussModelNormLemmas_prod_bar
import Theorems.hex_5e.hex_36.Thm_Formalism_L2_Th1_Top_OrthogonalGaussModelNormLemmas_sum_bar
import Theorems.hex_a4.hex_46.Thm_Formalism_L2_Th1_A_IsDer_map_intCast
import Theorems.hex_62.hex_a1.Thm_Formalism_L2_Th1_A_IsDer_map_mul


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
open Formalism.L2.Th1.A (logSer expSer wpReg shortW)
open Formalism.L2.Th1.D (normInt)
open Formalism.G (unitBall)
open Formalism.L2.Th1.Top.OrthogonalGaussModelNormLemmas
variable {p : ℕ} [Fact p.Prime] (ι : ℂ ≃+* ℂ_[p])
namespace Formalism.L2.Th1.Top.OrthogonalGaussModelNormLemmas
theorem _root_.solution {dK : ℕ} (hmod : dK % 4 = 3) (m : ℤ) (hN : ¬ (p : ℤ) ∣ normInt dK m 1) :
    ‖ι ((m : ℂ) + ((1 : ℤ) : ℂ) * omegaK dK)‖ = 1 := by
  refine norm_eq_one_of_quad (sum_bar ι dK m) (c := ((normInt dK m 1 : ℤ) : ℂ_[p])) ?_
    (norm_int p hN)
  rw [← map_mul, prod_bar hmod, map_intCast]
end Formalism.L2.Th1.Top.OrthogonalGaussModelNormLemmas
