-- Prove2me | solution 1 for PI.UnitaryGroupMassFormula.ScXuExists.scXuExists_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T05:29:51.865769+00:00
-- url     : https://prove2.me/submissions/4fa2e0b9-6bc7-4723-b282-31cebfb1c841

import Definitions.hex_04.hex_54.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeAutomorphismApprox_LocalIdempotentExistence
import Definitions.hex_dd.hex_1e.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeAutomorphismApprox_LinMain
import Definitions.hex_5d.hex_a0.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeAutomorphismApprox_GlueHoldsVar
import Definitions.hex_a3.hex_d4.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeAutomorphismApprox_Assemble
import Theorems.hex_60.hex_78.Thm_P2M_PI_UnitaryGroupMassFormula_ScXuExists_target_of__fbce93cba525
import Theorems.hex_a4.hex_16.Thm_PI_UnitaryGroupMassFormula_ScXuExists_Gl_glue_holds_var
import Theorems.hex_78.hex_d2.Thm_PI_UnitaryGroupMassFormula_ScXuExists_existsLatticeAutomorphismApprox
import Theorems.hex_f8.hex_8c.Thm_PI_UnitaryGroupMassFormula_ScXuExists_local_idempotent_existence


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.UnitaryGroupMassFormula PI.UnitaryGroupMassFormula.ScXuExists
namespace PI.UnitaryGroupMassFormula.ScXuExists
theorem _root_.solution (hS : LocSplitP) (hA : BridgeA) (hB : BridgeB) : _root_.PI.ScXuExists.Target :=
  target_of' local_idempotent_existence hS hA hB existsLatticeAutomorphismApprox Gl.glue_holds_var
end PI.UnitaryGroupMassFormula.ScXuExists
