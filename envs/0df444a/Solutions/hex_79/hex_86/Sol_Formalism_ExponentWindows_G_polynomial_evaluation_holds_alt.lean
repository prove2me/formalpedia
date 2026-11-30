-- Prove2me | solution 1 for Formalism.ExponentWindows.G.polynomial_evaluation_holds_alt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T22:35:24.977723+00:00
-- url     : https://prove2.me/submissions/cd3c67f7-4a2a-464e-bddb-6073c672ed6f

import Mathlib
import Definitions.hex_13.hex_82.Def_Formalism_DistinguishedUnitIdeals_ExistsConstOfInvariantMod
import Definitions.hex_98.hex_ed.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_Graded

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.ExponentWindows Formalism.ExponentWindows.G
namespace Formalism.ExponentWindows.G
theorem _root_.solution : PPeval := by
  intro R _ u ℓ E JS
  first
    | simp [PPoly, Polynomial.eval_prod, Polynomial.eval_finset_sum, mul_comm]
    | (unfold PPoly
       rw [Polynomial.eval_mul, Polynomial.eval_prod, Polynomial.eval_finset_sum]
       simp
       ring)
end Formalism.ExponentWindows.G
