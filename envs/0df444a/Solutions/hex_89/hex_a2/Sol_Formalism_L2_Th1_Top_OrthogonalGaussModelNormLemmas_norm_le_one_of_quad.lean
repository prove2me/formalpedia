-- Prove2me | solution 1 for Formalism.L2.Th1.Top.OrthogonalGaussModelNormLemmas.norm_le_one_of_quad
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T12:10:33.33327+00:00
-- url     : https://prove2.me/submissions/fd90d338-d55a-4e07-b369-ef96cba106d3

import Definitions.hex_1f.hex_4e.Def_Formalism_LocalToGlobal_TorsionIntegrality_UniformGaussModels_GoodModelAll
import Definitions.hex_8e.hex_9d.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussSumParity_KummerThetaLogarithms_SecondLogDerivativeUnique
import Definitions.hex_23.hex_75.Def_Formalism_LocalToGlobal_TorsionIntegrality_TorsionTranslationPowers_AnalyticTransOfAdd
import Definitions.hex_fe.hex_4d.Def_Formalism_LocalToGlobal_TorsionIntegrality_RamifiedCurveKernels_FinalA
import Definitions.hex_70.hex_f0.Def_Formalism_LocalToGlobal_TorsionIntegrality_RamifiedCurveKernels_FinalD
import Definitions.hex_13.hex_57.Def_Formalism_LocalToGlobal_TorsionIntegrality_UniformGaussModels_OrthogonalGaussModels_NormLeOneOfQuad
import Theorems.hex_f3.hex_76.Thm_Formalism_FG_FormalGroupCoefficients_hs
import Theorems.hex_75.hex_55.Thm_Formalism_L2_Th1_B_Ph_hs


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
namespace Formalism.L2.Th1.Top.OrthogonalGaussModelNormLemmas
theorem _root_.solution {K : Type} [NormedField K] [IsUltrametricDist K] {a b c : K} {t : ℤ}
    (hs : a + b = (t : K)) (hp : a * b = c) (hc : ‖c‖ ≤ 1) : ‖a‖ ≤ 1 := by
  by_contra h
  rw [not_le] at h
  have e : a ^ 2 = (t : K) * a - c := by
    rw [← hs, ← hp]
    ring
  have h1 : ‖a ^ 2‖ ≤ max ‖(t : K) * a‖ ‖c‖ := by
    rw [e, sub_eq_add_neg, ← norm_neg c]
    exact IsUltrametricDist.norm_add_le_max _ _
  have h2 : ‖(t : K) * a‖ ≤ ‖a‖ := by
    rw [norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (IsUltrametricDist.norm_intCast_le_one K t)
  have h3 : ‖c‖ ≤ ‖a‖ := hc.trans h.le
  have h4 : ‖a‖ ^ 2 ≤ ‖a‖ := by
    rw [← norm_pow]
    exact h1.trans (max_le h2 h3)
  nlinarith
end Formalism.L2.Th1.Top.OrthogonalGaussModelNormLemmas
