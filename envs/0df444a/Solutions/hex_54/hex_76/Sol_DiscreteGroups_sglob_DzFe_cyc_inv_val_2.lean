-- Prove2me | solution 2 for DiscreteGroups.sglob.DzFe.cyc_inv_val
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T10:29:04.416593+00:00
-- url     : https://prove2.me/submissions/c73f6569-5a6b-45db-b3ac-71222487aba8

import Mathlib
import Definitions.hex_08.hex_a7.Def_Development_DiscreteGroups_GlobalIrreducibility_DzFeMat
import Definitions.hex_d8.hex_e9.Def_Development_DiscreteGroups_GlobalIrreducibility_DzFeDec
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
open GlobalTheory.GLq GlobalTheory.Whittaker GlobalTheory.SmGL Matrix
open scoped Classical
open DiscreteGroups DiscreteGroups.sglob DiscreteGroups.sglob.DzFe
variable {g : ℕ} [Fact g.Prime] {m : ℕ}
theorem solution : (((cyc g (m + 1))⁻¹ : Gn g (m + 1)) : Mt g (m + 1)) =
    Matrix.of fun i k => if finRotate (m + 1) i = k then 1 else 0 := by 
  first | rfl | (ext; rfl) | (ext _; rfl) | (ext _ _; rfl)
