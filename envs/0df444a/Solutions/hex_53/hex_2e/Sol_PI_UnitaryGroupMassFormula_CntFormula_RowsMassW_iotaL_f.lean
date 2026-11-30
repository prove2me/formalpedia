-- Prove2me | solution 1 for PI.UnitaryGroupMassFormula.CntFormula.RowsMassW.iotaL_f
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T12:28:38.633198+00:00
-- url     : https://prove2.me/submissions/dee64708-ab5d-4142-b2c8-ce2dbf7ba967

import Mathlib
import Definitions.hex_f1.hex_3d.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountingFormula_StabFSymmMemPerp
import Definitions.hex_90.hex_bf.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountingFormula_RowClassOfSplit
import Theorems.hex_71.hex_ac.Thm_PI_UnitaryGroupMassFormula_CntFormula_RowsMassW_hT_f_xc
import Theorems.hex_2b.hex_0c.Thm_PI_UnitaryGroupMassFormula_CntFormula_RowsMassW_iotaL_mk
import Theorems.hex_ab.hex_6d.Thm_Reformulated_AutPerF_Bst_induction_on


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
variable {D : D7} {T : D.host.E} {F0 : FlagG (VS D) D.R.rS T}
variable {f f' : Fin D.R.rS → (VS D).V}
namespace PI.UnitaryGroupMassFormula.CntFormula.RowsMassW
theorem _root_.solution (hf' : IsDualF F0 f') (m : WbQ D F0) (a : Fin D.R.rS) : (VS D).hT (f' a) (iotaL hf' m) = 0 := by
  induction m using Submodule.Quotient.induction_on with | H w => ?_
  rw [iotaL_mk, map_sub, hT_f_xc hf', sub_self]
end PI.UnitaryGroupMassFormula.CntFormula.RowsMassW
