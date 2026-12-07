-- Prove2me | solution 2 for PI.ZuckTensorWork.Cj.inner_def
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T05:52:18.286429+00:00
-- url     : https://prove2.me/submissions/ab08dc7d-647d-4ae2-b990-2468dcbd686b

import Mathlib
import Definitions.hex_76.hex_3b.Def_Formalism_PeriodIntegrals_UpqRep
import Definitions.hex_d6.hex_7b.Def_Formalism_PeriodIntegrals_IsLowUnitH
import Definitions.hex_57.hex_39.Def_Formalism_PeriodIntegrals_ZuckTensor
import Definitions.hex_01.hex_b4.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ZuckermanTensor_DualDefs
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Finset
open scoped InnerProductSpace
noncomputable section
open PI PI.ZuckTensorWork
open PI.UpqRep PI.ZuckTensor
open PI.ZuckTensorWork.Cj
variable {H : Type}
variable [NormedAddCommGroup H] [InnerProductSpace ℂ H]
theorem solution (x y : Cj H) : ⟪x, y⟫_ℂ = ⟪un y, un x⟫_ℂ := by 
  rfl
