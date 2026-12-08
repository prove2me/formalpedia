-- Prove2me | solution 2 for PI.VolStabW.continuous_sgl
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T11:27:25.8066+00:00
-- url     : https://prove2.me/submissions/69f9c131-2ddc-4b7c-8264-210c033f3df9

import Mathlib
import Definitions.hex_e4.hex_dd.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_WeilStabilizerVolume_LocDensSAChar
import Definitions.hex_b9.hex_99.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_WeilStabilizerVolume_LocDensChLift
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
open PI PI.VolStabW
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
