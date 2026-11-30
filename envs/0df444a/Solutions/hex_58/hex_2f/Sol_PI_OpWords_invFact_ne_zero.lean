-- Prove2me | solution 1 for PI.OpWords.invFact_ne_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-25T10:08:27.594673+00:00
-- url     : https://prove2.me/submissions/db03cae4-7d52-4f43-8d32-af5fe8eb2759

import Mathlib
import Definitions.hex_a5.hex_bd.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_PolynomialDifferentialWords_KappaRight
import Definitions.hex_c9.hex_e5.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_PolynomialDifferentialWords_KappaCoeff
import Theorems.hex_cd.hex_a0.Thm_PI_OpWords_prodFact_ne_zero

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Finsupp
noncomputable section
open PI PI.OpWords
variable {K : Type} [Field K] {k d : ℕ}
namespace PI.OpWords
theorem _root_.solution [CharZero K] (g : Fin k →₀ ℕ) : invFact K g ≠ 0 := by
  unfold invFact
  exact inv_ne_zero (prodFact_ne_zero g)
end PI.OpWords
