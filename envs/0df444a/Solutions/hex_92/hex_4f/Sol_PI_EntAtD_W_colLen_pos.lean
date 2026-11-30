-- Prove2me | solution 1 for PI.EntAtD.W.colLen_pos
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T12:13:56.449504+00:00
-- url     : https://prove2.me/submissions/93813cb6-5a18-48d4-8840-d2924b5872bf

import Mathlib
import Definitions.hex_68.hex_6a.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_PartialDerivativeMinors_PMinorAff
import Definitions.hex_56.hex_24.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_MsMul
import Definitions.hex_44.hex_97.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_PartialDerivativeMinors_LapForms

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open PI PI.EntAtD PI.EntAtD.W
open PI.EntAtD MvPolynomial
variable {H : Type} {N0 N1 : ℕ}
namespace PI.EntAtD.W
theorem _root_.solution (α : YoungDiagram) (c : Fin (α.rowLen 0)) : 0 < α.colLen c := by
  rw [← YoungDiagram.mem_iff_lt_colLen]
  exact YoungDiagram.mem_iff_lt_rowLen.mpr c.2
end PI.EntAtD.W
