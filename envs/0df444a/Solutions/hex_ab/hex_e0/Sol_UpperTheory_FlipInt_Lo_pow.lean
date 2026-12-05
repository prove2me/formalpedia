-- Prove2me | solution 1 for UpperTheory.FlipInt.Lo_pow
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T08:09:35.763704+00:00
-- url     : https://prove2.me/submissions/7c2b7b32-5939-4b26-9c2e-6a352c0f7a70

import Mathlib
import Definitions.hex_cf.hex_40.Def_Development_AbelianVarietyTheory_Definitions_Divisors_OmAUnipFourierInv
import Definitions.hex_5d.hex_d6.Def_Development_AutomorphicArithmetic_DivisorFrames_IntegralMemAddSubgroupOfRamifiedTwistedInvariant
import Definitions.hex_97.hex_99.Def_Development_AutomorphicArithmetic_DivisorFrames_ExistsMemKOEqStdFrameMulOfIsPrimFrame
import Definitions.hex_f5.hex_67.Def_Development_AutomorphicArithmetic_DivisorFrames_IsIntegralUnitCharOfConductorLe
import Definitions.hex_05.hex_ee.Def_Development_AutomorphicArithmetic_DivisorFrames_HaarVolSelfEqOneOfOpenSubgroupLeKO
import Definitions.hex_a7.hex_21.Def_Development_AutomorphicArithmetic_DivisorFrames_FourierSumBlockTransposeInvEq
import Definitions.hex_04.hex_e2.Def_Development_AutomorphicArithmetic_DivisorFrames_NuDetMulSliceBBlockAction
import Definitions.hex_e6.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SumOKEx
import Definitions.hex_32.hex_48.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsTranslatesEqPrimFrameLat
import Definitions.hex_6f.hex_25.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SplitThetaGridIsAdmissibleFlipTensorStatement
import Definitions.hex_6a.hex_67.Def_Development_AutomorphicArithmetic_LocalEmbeddings_FlipInt
import Theorems.hex_70.hex_d5.Thm_UpperTheory_FlipInt_mem_Lo
import Theorems.hex_29.hex_c5.Thm_UpperTheory_FlipInt_Lo_zero

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.SplitFlip GlobalTheory.SplitWeil
attribute [-instance] Formalism.DoubleCosetMeasures.instMeasGL Formalism.DoubleCosetMeasures.instMeasMat
noncomputable section
open UpperTheory UpperTheory.FlipInt
open MeasureTheory ValuativeRel Matrix
open scoped Pointwise

private theorem mulMemLo {q a b : ℕ} {x y : ℂ} (hx : x ∈ Lo q a) (hy : y ∈ Lo q b) : x * y ∈ Lo q (a + b) := by
  rw [UpperTheory.FlipInt.mem_Lo] at *
  have := hx.mul hy
  rwa [show (q : ℂ) ^ a * x * ((q : ℂ) ^ b * y) = (q : ℂ) ^ (a + b) * (x * y) by ring] at this

theorem solution {q a : ℕ} {x : ℂ} (hx : x ∈ Lo q a) : ∀ n : ℕ, x ^ n ∈ Lo q (n * a)
  | 0 => by simpa using UpperTheory.FlipInt.Lo_zero isIntegral_one
  | n + 1 => by rw [pow_succ, Nat.succ_mul]; exact mulMemLo (solution hx n) hx
