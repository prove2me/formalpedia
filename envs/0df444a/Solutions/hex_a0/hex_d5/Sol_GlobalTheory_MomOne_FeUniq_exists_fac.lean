-- Prove2me | solution 1 for GlobalTheory.MomOne.FeUniq.exists_fac
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T13:02:36.465457+00:00
-- url     : https://prove2.me/submissions/6aade8f4-72b3-4517-bd8c-9e599c9b85df

import Mathlib
import Definitions.hex_99.hex_f2.Def_Development_AbelianVarietyTheory_Definitions_Jets_CmLatticeCommutatorPairingPowEqOneOfGoodLift
import Definitions.hex_f0.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ConstantCoeffSubstEq

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PowerSeries GlobalTheory.MomOne
open scoped ComplexConjugate BigOperators Topology
open GlobalTheory GlobalTheory.MomOne GlobalTheory.MomOne.FeUniq
variable {q : ℕ} [Fact q.Prime]
namespace GlobalTheory.MomOne.FeUniq
theorem _root_.solution {f : ℂ_[q]⟦X⟧} (hf : f ≠ 0) :
    ∃ (n : ℕ) (Q : ℂ_[q]⟦X⟧), f = X ^ n * Q ∧ constantCoeff Q ≠ 0 :=
  ⟨f.order.toNat, divXPowOrder f, X_pow_order_mul_divXPowOrder.symm, by
    rw [Ne, constantCoeff_divXPowOrder_eq_zero_iff]; exact hf⟩
end GlobalTheory.MomOne.FeUniq
