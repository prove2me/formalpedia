-- Prove2me | solution 2 for PI.AprimeInfW.continuous_rmulT
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T11:40:22.555486+00:00
-- url     : https://prove2.me/submissions/6fe8d63c-6627-4d10-965b-76c03187a5e6

import Mathlib
import Definitions.hex_09.hex_a7.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ArchimedeanOrbitMeasures_ConstSm
import Definitions.hex_82.hex_e6.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ArchimedeanOrbitMeasures_ConstPush
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.AprimeInfW
open MeasureTheory Topology Filter NumberField Formalism.BasicNotions Formalism.L2.SG.HidaSetting Formalism.L2.SG.RealObj Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
  Formalism.L2.SG.Sub Formalism.L2.SG.TypedSets Formalism.L2.SG.Pf.NcReal
open scoped TensorProduct
theorem solution {D : D7} (X : HidaSetting D) (Y : TupI X) : Continuous (fun b : MfI X => rmulT X b Y) := by
  try intros
  first
  | fun_prop
  | continuity
  | measurability
  | simp_all
  | aesop
  | (try unfold MfI; try unfold rmulT; first | fun_prop | continuity | measurability | simp_all | aesop)
