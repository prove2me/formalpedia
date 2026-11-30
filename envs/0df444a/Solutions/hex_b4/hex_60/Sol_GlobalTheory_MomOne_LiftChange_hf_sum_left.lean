-- Prove2me | solution 1 for GlobalTheory.MomOne.LiftChange.hf_sum_left
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T12:58:22.657503+00:00
-- url     : https://prove2.me/submissions/b3947dd3-b7fe-4b8e-a11a-ce61e5a6356a

import Mathlib
import Definitions.hex_1b.hex_aa.Def_Formalism_LocalToGlobal_KernelLattices_DeterminantCokernelCount_CokernelIndexFactors_StatementB
import Definitions.hex_99.hex_f2.Def_Development_AbelianVarietyTheory_Definitions_Jets_CmLatticeCommutatorPairingPowEqOneOfGoodLift
import Definitions.hex_cf.hex_63.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_OpUConstMul
import Definitions.hex_37.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_CmThetaOperatorInvariantOfLiftCongrOne

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.MomOne Formalism.L2.Ker.JMB
open scoped ComplexConjugate BigOperators ComplexOrder
open GlobalTheory GlobalTheory.MomOne GlobalTheory.MomOne.LiftChange
variable {g : ℕ}
open scoped ComplexConjugate BigOperators ComplexOrder
variable {g : ℕ}
namespace GlobalTheory.MomOne.LiftChange
namespace _root_.GlobalTheory.MomOne.LiftChange
theorem _root_.solution (Hm : Matrix (Fin g) (Fin g) ℂ) {r : ℕ} (x : Fin r → Fin g → ℂ)
    (y : Fin g → ℂ) :
    _root_.Formalism.L2.Ker.JMB.hf Hm (∑ i, x i) y = ∑ i, _root_.Formalism.L2.Ker.JMB.hf Hm (x i) y := by
  unfold _root_.Formalism.L2.Ker.JMB.hf
  simp only [Finset.sum_apply, Finset.sum_mul]
  conv_rhs => rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun a _ => Finset.sum_comm
end _root_.GlobalTheory.MomOne.LiftChange
end GlobalTheory.MomOne.LiftChange
