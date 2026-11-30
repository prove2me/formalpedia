-- Prove2me | solution 1 for Formalism.CL.coeff_phiPoly
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T19:26:03.997371+00:00
-- url     : https://prove2.me/submissions/ef070d58-124d-4493-99fa-7b6cc69cbaeb

import Definitions.hex_04.hex_a8.Def_Formalism_WachModuleLifts_Statement
import Definitions.hex_12.hex_3e.Def_Formalism_WachModuleLifts_WachModuleProofs_LemmaCLower

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Finset
noncomputable section
open Formalism Formalism.CL
variable {p : ℕ} [hp : Fact p.Prime]
namespace Formalism.CL
theorem _root_.solution (j : ℕ) : (phiPoly p).coeff j =
    (if j = p then 1 else 0) - (p : ℚ_[p]) * (if j = p - 1 then 1 else 0) +
      (if j = 0 then (p : ℚ_[p]) else 0) := by
  simp only [phiPoly, Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_C_mul,
    Polynomial.coeff_X_pow, Polynomial.coeff_C]
end Formalism.CL
