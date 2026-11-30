-- Prove2me | solution 1 for GlobalTheory.MomOne.ThetaDecomp.exp_rat_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T13:05:34.579889+00:00
-- url     : https://prove2.me/submissions/57d3cf7f-4394-4da9-afcb-b1b84c093191

import Mathlib
import Definitions.hex_1b.hex_aa.Def_Formalism_LocalToGlobal_KernelLattices_DeterminantCokernelCount_CokernelIndexFactors_StatementB
import Definitions.hex_99.hex_f2.Def_Development_AbelianVarietyTheory_Definitions_Jets_CmLatticeCommutatorPairingPowEqOneOfGoodLift
import Definitions.hex_cf.hex_63.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_OpUConstMul
import Definitions.hex_30.hex_21.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_HeisenbergOperatorsOrthogonalFrameCoords
import Definitions.hex_03.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsCmThetaEqSumProdTranslates

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.MomOne Formalism.L2.Ker.JMB
open scoped ComplexConjugate BigOperators
open GlobalTheory GlobalTheory.MomOne GlobalTheory.MomOne.ThetaDecomp
namespace GlobalTheory.MomOne.ThetaDecomp
theorem _root_.solution (r : ℚ) : Complex.exp ((Real.pi : ℂ) * Complex.I * (r : ℂ)) ∈ Qbar := by
  rw [mem_algebraicClosure_iff]
  refine IsAlgebraic.of_pow (n := 2 * r.den) (by have := r.den_pos; omega) ?_
  have : Complex.exp ((Real.pi : ℂ) * Complex.I * (r : ℂ)) ^ (2 * r.den) = 1 := by
    rw [← Complex.exp_nat_mul, Complex.exp_eq_one_iff]
    refine ⟨r.num, ?_⟩
    have : (r.num : ℂ) = r * r.den := by exact_mod_cast (Rat.mul_den_eq_num r).symm
    rw [this]; push_cast; ring
  rw [this]; exact isAlgebraic_one
end GlobalTheory.MomOne.ThetaDecomp
