-- Prove2me | solution 1 for PI.ComplexConjugateDerivative.ss_ev
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T12:13:45.220153+00:00
-- url     : https://prove2.me/submissions/9eadf12e-7edb-4975-91bb-c0f1afa42006

import Definitions.hex_af.hex_f0.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ChainRuleSecondOrder_HasDerivAtDOf
import Definitions.hex_fe.hex_dc.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ChainRuleSecondOrder_SmoothClassInFiniteOrder
import Theorems.hex_86.hex_6d.Thm_PI_ComplexConjugateDerivative_ss_D


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Finset
noncomputable section
open PI PI.ComplexConjugateDerivative
open Formalism.QuantumDeterminants Formalism.FourierDecayAlt
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {k r : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
namespace PI.ComplexConjugateDerivative
theorem _root_.solution : ∀ (ks : List Bool) (xs : List (B.Mat k r)) {f : B.Mat k r → E},
    (∀ X ∈ xs, B.inLie k r X) → SS k r f → SS k r (ev ks xs f)
  | [], _, _, _, hf => by simpa [ev] using hf
  | _ :: _, [], _, _, hf => by simpa [ev] using hf
  | b :: ks, X :: xs, f, hxs, hf => by
    show SS k r (D b X (ev ks xs f))
    exact ss_D (solution ks xs (fun Y hY => hxs Y (List.mem_cons_of_mem _ hY)) hf) (hxs X List.mem_cons_self)
end PI.ComplexConjugateDerivative
