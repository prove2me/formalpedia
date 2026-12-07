-- Prove2me | solution 1 for P2M_GlobalTheory_T_descN_eq_X_pow_mul_iterate_derivative__d11c828ce74b
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T11:20:50.088503+00:00
-- url     : https://prove2.me/submissions/38677ff8-6bd7-43a3-a485-2006bcf61664

import Mathlib
import Definitions.hex_77.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DescNEqXPowMulIterateDerivative
import Mathlib
import Definitions.hex_cc.hex_78.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ExistsIterateDerivative
import Definitions.hex_b3.hex_64.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DescNEqXPowMulIterateDerivativeStatement
import Theorems.hex_05.hex_1c.Thm_GlobalTheory_BKReal_descN_eq_X_pow_mul_iterate_derivative


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc TensorProduct PowerSeries GlobalTheory.Prism GlobalTheory.BK GlobalTheory.BKReal Matrix
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (K : Type) [NormedField K] (p : ℕ) (f : K⟦X⟧), descN K p f = X ^ p * (⇑(derivative K))^[p] f := by
  first | exact @GlobalTheory.BKReal.descN_eq_X_pow_mul_iterate_derivative | exact GlobalTheory.BKReal.descN_eq_X_pow_mul_iterate_derivative | (intros; apply GlobalTheory.BKReal.descN_eq_X_pow_mul_iterate_derivative <;> assumption)
end _root_.GlobalTheory.T
