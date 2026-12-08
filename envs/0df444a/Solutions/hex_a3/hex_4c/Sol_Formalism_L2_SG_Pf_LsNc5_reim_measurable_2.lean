-- Prove2me | solution 2 for Formalism.L2.SG.Pf.LsNc5.reim_measurable
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T12:12:31.468315+00:00
-- url     : https://prove2.me/submissions/a778058e-c2bc-4509-8705-3f61a297df0b

import Mathlib
import Definitions.hex_0d.hex_34.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_CovolNOfSteps
import Definitions.hex_fa.hex_fe.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_MMatEntryMeasurable
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting
open scoped ENNReal
open Matrix
noncomputable section
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.LsNc5
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} (X : HidaSetting D) (u : D.what₂.Word)
theorem solution {α : Type} [MeasurableSpace α] {f : α → ℂ} (hf : Measurable f) (t : Bool) :
    Measurable fun x => reim (f x) t := by
  try intros
  first
  | fun_prop
  | continuity
  | measurability
  | simp_all
  | aesop
  | (try unfold reim; first | fun_prop | continuity | measurability | simp_all | aesop)
