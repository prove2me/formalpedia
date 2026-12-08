-- Prove2me | solution 2 for PI.VolStabSW.continuous_sgl
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T11:27:25.831495+00:00
-- url     : https://prove2.me/submissions/cfe63f03-b79f-4b9b-97a5-98d956a3a7a5

import Mathlib
import Definitions.hex_19.hex_58.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerOrbitVolume_LocDensSAChar
import Definitions.hex_cf.hex_7a.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerOrbitVolume_LocDensChLift
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Complex
open PI PI.VolStabSW
open Classical
theorem solution {F : Type} [Field F] (v : InfinitePlace F) : Continuous (sgl v) := by
  try intros
  first
  | fun_prop
  | continuity
  | measurability
  | simp_all
  | aesop
  | (try unfold sgl; first | fun_prop | continuity | measurability | simp_all | aesop)
