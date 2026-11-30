-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.NFx4.NO.blk
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T04:50:31.781376+00:00
-- url     : https://prove2.me/submissions/934358f6-cbc4-414e-8d87-fa3bdd1367c6

import Definitions.hex_ad.hex_14.Def_Formalism_HermitianCurvature_ActualZetaSmooth
import Definitions.hex_5d.hex_54.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ActualAdjointnessFromHermitian
import Definitions.hex_49.hex_75.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ModelLevelMultiplier
import Definitions.hex_d8.hex_af.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_NormalFormOrderZeroOfParts

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Finset
open scoped ContDiff
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.NFx4 Formalism.FourierDecayAlt.P.NFx4.NO
open Formalism.FourierDecayAlt Formalism.REAL Formalism.QuantumDeterminants
variable {R : Type} [Ring R] [Module ℂ R] [IsScalarTower ℂ R R] [SMulCommClass ℂ R R] [NoZeroSMulDivisors ℂ R]
namespace Formalism.FourierDecayAlt.P.NFx4.NO
theorem _root_.solution {c : ℂ} (hc : c ≠ 0) {Q1 Q2 T T22 W U B : R} (hE : Q1 * T * Q2 = c • B) (h22 : T22 * Q2 = 0)
    (hcomm : T * W = W * T + U * T22) (h1 : Q1 * W = W * Q1) (h2 : Q2 * W = W * Q2) : B * W = W * B := by
  have e : c • (B * W) = c • (W * B) := by
    rw [← smul_mul_assoc, ← hE, ← mul_smul_comm, ← hE]
    calc Q1 * T * Q2 * W = Q1 * (T * W) * Q2 := by rw [mul_assoc (Q1 * T), h2]; simp only [mul_assoc]
      _ = Q1 * (W * T + U * T22) * Q2 := by rw [hcomm]
      _ = (Q1 * W) * T * Q2 + Q1 * U * (T22 * Q2) := by simp only [mul_add, add_mul, mul_assoc]
      _ = W * (Q1 * T * Q2) := by rw [h22, h1]; simp only [mul_zero, add_zero, mul_assoc]
  exact smul_right_injective R hc e
end Formalism.FourierDecayAlt.P.NFx4.NO
