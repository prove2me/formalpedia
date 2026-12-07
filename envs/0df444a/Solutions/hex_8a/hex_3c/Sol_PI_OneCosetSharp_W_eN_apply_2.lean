-- Prove2me | solution 2 for PI.OneCosetSharp.W.eN_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T05:44:38.061907+00:00
-- url     : https://prove2.me/submissions/4c6eca6f-5177-4d46-ad05-fe2eda40f854

import Definitions.hex_ab.hex_72.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_projection2_MemFlagUnipotent
import Definitions.hex_2a.hex_3c.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_projection2_GaStep
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.OneCosetSharp PI.OneCosetSharp.W
open Loc LocE
variable {k : Type} [Field k] {n c : ℕ}
theorem solution (N i : ℕ) (l : Fin N) : eN k N i l = if l.1 = i then 1 else 0 := by 
  rfl
