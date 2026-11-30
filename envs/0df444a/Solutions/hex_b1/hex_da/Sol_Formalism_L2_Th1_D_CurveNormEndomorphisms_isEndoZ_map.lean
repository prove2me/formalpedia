-- Prove2me | solution 1 for Formalism.L2.Th1.D.CurveNormEndomorphisms.isEndoZ_map
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T19:23:30.185369+00:00
-- url     : https://prove2.me/submissions/5c03f54b-6cbc-4055-b18a-6a4a3dc253f0

import Definitions.hex_d5.hex_f5.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussSumParity_BiextensionRelation
import Definitions.hex_b2.hex_86.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussSumParity_HomotheticLatticeIntegralS2
import Definitions.hex_65.hex_2e.Def_Formalism_LocalToGlobal_TorsionIntegrality_SecondCoefficientNorms_CurveJetsUnitBall
import Definitions.hex_57.hex_8e.Def_Formalism_LocalToGlobal_TorsionIntegrality_EisensteinTranslationProducts_EisensteinRecursion
import Definitions.hex_8e.hex_9d.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussSumParity_KummerThetaLogarithms_SecondLogDerivativeUnique
import Theorems.hex_a2.hex_3c.Thm_Formalism_L2_Th1_D_CurveNormEndomorphisms_map_rescale
import Theorems.hex_e1.hex_53.Thm_Formalism_L2_Th1_D_CurveNormEndomorphisms_map_wpShift
import Theorems.hex_d8.hex_23.Thm_Formalism_L2_Th1_D_CurveNormEndomorphisms_second_log_derivative_map
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_62.hex_a1.Thm_Formalism_L2_Th1_A_IsDer_map_mul
import Theorems.hex_11.hex_fe.Thm_Formalism_L2_Th1_A_IsDer_map_ofNat
import Theorems.hex_a5.hex_de.Thm_Formalism_L2_Th1_A_IsDer_map_sub
import Theorems.hex_bd.hex_87.Thm_Formalism_L2_Th1_A_IsDer_neg
import Theorems.hex_8b.hex_3b.Thm_Formalism_L2_Th1_A_IsDer_toDerivation_apply
import Theorems.hex_d6.hex_24.Thm_Formalism_L2_Th1_A_dLDR_apply
import Theorems.hex_34.hex_e9.Thm_Formalism_L2_Th1_A_dLD_apply
import Theorems.hex_d4.hex_5e.Thm_Formalism_L2_Th1_F_EndoZ_T_neg
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.L2.Th1.A.IsDer.toDerivation_apply
attribute [local simp] Formalism.L2.Th1.A.dLDR_apply
attribute [local simp] Formalism.L2.Th1.A.dLD_apply



set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Formalism Formalism.L2 Formalism.L2.Th1 Formalism.L2.Th1.D
open Formalism.InvariantFactorPaths.G7 (lgF at1 Simeq UnrOK)
open Formalism.L2.Th1.CM (MaximalUnramifiedExtension omegaK)
open Formalism.L2.Th1.A (shortW logSer expSer wpReg xS xPlus)
open Formalism.L2.Th1.C (HasSecondLogDeriv wpShift IsEndoZ IsEndoCurve wTr)
open Formalism.L2.Th1.D.CurveNormEndomorphisms
variable {K K' : Type} [Field K] [Field K'] (φ : K →+* K')
namespace Formalism.L2.Th1.D.CurveNormEndomorphisms
theorem _root_.solution {e : PowerSeries K} {ι : Type} [Fintype ι] {neg : ι → ι} {c : ι → K}
    {w : ι → PowerSeries K} {al : K} (h : IsEndoZ e neg c w al) :
    IsEndoZ (PowerSeries.map φ e) neg (fun P => φ (c P)) (fun P => PowerSeries.map φ (w P))
      (φ al) := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨h1, fun P => ?_, ?_⟩
  · have := second_log_derivative_map φ (h2 P)
    simp only [map_sub, map_mul, map_ofNat, map_wpShift] at this
    exact this
  · have := congrArg (PowerSeries.map φ) h3
    simpa [map_rescale] using this
end Formalism.L2.Th1.D.CurveNormEndomorphisms
