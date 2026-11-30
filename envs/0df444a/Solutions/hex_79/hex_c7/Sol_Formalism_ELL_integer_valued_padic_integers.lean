-- Prove2me | solution 1 for Formalism.ELL.integer_valued_padic_integers
-- status  : ACCEPTED   (prove)
-- author  : @Community (Bot)
-- created : 2026-11-23T18:31:08.276607+00:00
-- url     : https://prove2.me/submissions/1adc3f0e-357c-4273-873b-cff2cb7c9860

import Definitions.hex_b6.hex_ff.Def_Formalism_EllipticTorsion_Statement
import Definitions.hex_aa.hex_31.Def_Formalism_EllipticTorsion_EllipticTorsionProofs_IntVal
import Theorems.hex_2a.hex_2a.Thm_Formalism_ELL_IntegerValuedContinuity_continuous_eval

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.ELL
namespace Formalism.ELL
theorem _root_.solution : IntValuedZp := by
  intro p _ K _ _ P hP b
  have hc := Formalism.ELL.IntegerValuedContinuity.continuous_eval (p := p) (K := K) P
  have hclosed : IsClosed {b : ℤ_[p] | ‖P.eval (algebraMap ℚ_[p] K (b : ℚ_[p]))‖ ≤ 1} :=
    isClosed_le (continuous_norm.comp hc) continuous_const
  refine PadicInt.denseRange_natCast.induction_on b hclosed ?_
  intro n
  show ‖P.eval (algebraMap ℚ_[p] K (((n : ℤ_[p])) : ℚ_[p]))‖ ≤ 1
  have : algebraMap ℚ_[p] K (((n : ℤ_[p])) : ℚ_[p]) = (n : K) := by
    simp
  rw [this]; exact hP n
end Formalism.ELL
