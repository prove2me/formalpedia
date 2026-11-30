-- Prove2me | solution 1 for PI.UnitaryGroupMassFormula.CntFormula.RowsMassW.hT_split
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T12:42:20.917126+00:00
-- url     : https://prove2.me/submissions/073354c5-b02b-43d1-85f1-64d81a8ce4d5

import Mathlib
import Definitions.hex_f1.hex_3d.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountingFormula_StabFSymmMemPerp
import Definitions.hex_90.hex_bf.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountingFormula_RowClassOfSplit
import Theorems.hex_cf.hex_7b.Thm_PI_UnitaryGroupMassFormula_CntFormula_RowsMassW_yc_mem_span
import Theorems.hex_f6.hex_04.Thm_PI_UnitaryGroupMassFormula_CntFormula_RowsMassW_hspan_span
import Theorems.hex_3a.hex_d2.Thm_PI_UnitaryGroupMassFormula_CntFormula_RowsMassW_hT_yc_right

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Module Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.BasicNotions Formalism.L2.SG.CntLocal
open Classical
noncomputable section
open PI PI.UnitaryGroupMassFormula PI.UnitaryGroupMassFormula.CntFormula PI.UnitaryGroupMassFormula.CntFormula.RowsMassW
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {T : D.host.E} (F0 : FlagG (VS D) D.R.rS T)
variable {F0}
variable {f : Fin D.R.rS → (VS D).V}
namespace PI.UnitaryGroupMassFormula.CntFormula.RowsMassW
theorem _root_.solution (hf : IsDualF F0 f) (v w : (VS D).V) :
    (VS D).hT v w = (VS D).hT (v - ycL F0 f v) (w - ycL F0 f w) + (VS D).hT (xcL F0 f (v - ycL F0 f v)) w +
      star ((VS D).hT (xcL F0 f (w - ycL F0 f w)) v) := by
  have A1 := hT_yc_right hf (v - ycL F0 f v) w
  have A2 : (VS D).hT (ycL F0 f v) (w - ycL F0 f w) = star ((VS D).hT (xcL F0 f (w - ycL F0 f w)) v) := by
    rw [hT_swap D, hT_yc_right hf]
  have A3 : (VS D).hT (ycL F0 f v) (ycL F0 f w) = 0 := hspan_span hf (yc_mem_span v) (yc_mem_span w)
  have e : (VS D).hT v w = (VS D).hT ((v - ycL F0 f v) + ycL F0 f v) ((w - ycL F0 f w) + ycL F0 f w) := by
    rw [sub_add_cancel, sub_add_cancel]
  rw [e, map_add, map_add, LinearMap.add_apply, LinearMap.add_apply, A1, A2, A3]
  ring
end PI.UnitaryGroupMassFormula.CntFormula.RowsMassW
