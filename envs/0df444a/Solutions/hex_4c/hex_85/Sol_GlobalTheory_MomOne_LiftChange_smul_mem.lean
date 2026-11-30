-- Prove2me | solution 1 for GlobalTheory.MomOne.LiftChange.smul_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T12:58:28.255413+00:00
-- url     : https://prove2.me/submissions/4889b767-df68-4fe5-8881-58d97358c580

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
theorem _root_.solution (S : _root_.Formalism.L2.Ker.JMB.Setup g) (hS : S.Ok) {a : ℂ}
    (ha : a ∈ _root_.Formalism.L2.Ker.JMB.OK S.d) {x : Fin g → ℂ} (hx : x ∈ S.La) :
    a • x ∈ S.La := by
  obtain ⟨-, -, -, -, -, hw, -⟩ := hS
  unfold _root_.Formalism.L2.Ker.JMB.OK at ha
  obtain ⟨u, v, rfl⟩ := ha
  rw [add_smul, mul_smul]
  refine add_mem ?_ ?_
  · rw [show ((u : ℂ) • x) = u • x from (Int.cast_smul_eq_zsmul ℂ u x)]
    exact S.La.smul_mem u hx
  · rw [show ((v : ℂ) • (_root_.Formalism.L2.Ker.JMB.w0 S.d • x)) = v • (_root_.Formalism.L2.Ker.JMB.w0 S.d • x) from
      (Int.cast_smul_eq_zsmul ℂ v _)]
    exact S.La.smul_mem v (hw x hx)
end _root_.GlobalTheory.MomOne.LiftChange
end GlobalTheory.MomOne.LiftChange
