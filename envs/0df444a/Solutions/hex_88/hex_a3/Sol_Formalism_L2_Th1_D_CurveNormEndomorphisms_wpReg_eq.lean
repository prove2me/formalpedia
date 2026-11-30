-- Prove2me | solution 1 for Formalism.L2.Th1.D.CurveNormEndomorphisms.wpReg_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T12:01:32.878864+00:00
-- url     : https://prove2.me/submissions/dd4ae462-60f0-430f-85e9-e6c9639dd473

import Definitions.hex_d5.hex_f5.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussSumParity_BiextensionRelation
import Definitions.hex_b2.hex_86.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussSumParity_HomotheticLatticeIntegralS2
import Definitions.hex_65.hex_2e.Def_Formalism_LocalToGlobal_TorsionIntegrality_SecondCoefficientNorms_CurveJetsUnitBall
import Definitions.hex_57.hex_8e.Def_Formalism_LocalToGlobal_TorsionIntegrality_EisensteinTranslationProducts_EisensteinRecursion
import Definitions.hex_8e.hex_9d.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussSumParity_KummerThetaLogarithms_SecondLogDerivativeUnique
import Theorems.hex_06.hex_19.Thm_Formalism_L2_Th1_A_bridgeWp
import Theorems.hex_0e.hex_7c.Thm_Formalism_L2_Th1_A_shortInv
import Theorems.hex_d1.hex_73.Thm_Formalism_L2_Th1_F_isWpUnique
import Theorems.hex_fe.hex_6e.Thm_Formalism_L2_Th1_F_pOfIsWp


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
open Formalism Formalism.L2 Formalism.L2.Th1 Formalism.L2.Th1.D
open Formalism.InvariantFactorPaths.G7 (lgF at1 Simeq UnrOK)
open Formalism.L2.Th1.CM (MaximalUnramifiedExtension omegaK)
open Formalism.L2.Th1.A (shortW logSer expSer wpReg xS xPlus)
open Formalism.L2.Th1.C (HasSecondLogDeriv wpShift IsEndoZ IsEndoCurve wTr)
open Formalism.L2.Th1.D.CurveNormEndomorphisms
namespace Formalism.L2.Th1.D.CurveNormEndomorphisms
theorem _root_.solution {K : Type} [Field K] [CharZero K] (g2 g3 : K) :
    wpReg (shortW g2 g3) = Formalism.L2.Th1.F.pOf g2 g3 := by
  have h := Formalism.L2.Th1.A.bridgeWp K (shortW g2 g3)
  obtain ⟨-, e2, e3, -⟩ := Formalism.L2.Th1.A.shortInv K g2 g3
  rw [e2, e3] at h
  exact Formalism.L2.Th1.F.isWpUnique K g2 g3 _ _ h (Formalism.L2.Th1.F.pOfIsWp K g2 g3)
end Formalism.L2.Th1.D.CurveNormEndomorphisms
