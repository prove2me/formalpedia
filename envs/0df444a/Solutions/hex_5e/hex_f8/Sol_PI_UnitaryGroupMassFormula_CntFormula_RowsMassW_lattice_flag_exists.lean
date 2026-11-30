-- Prove2me | solution 1 for PI.UnitaryGroupMassFormula.CntFormula.RowsMassW.lattice_flag_exists
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T13:10:00.369424+00:00
-- url     : https://prove2.me/submissions/b66e5caf-38b8-402e-9591-c97fc8ec8f3b

import Mathlib
import Definitions.hex_c9.hex_e1.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountingFormula_RsMemPerpIff
import Definitions.hex_76.hex_e3.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountingFormula_LatticeFlagExists
import Theorems.hex_56.hex_fc.Thm_PI_UnitaryGroupMassFormula_CntFormula_RowsMassW_rs_z_mem
import Theorems.hex_83.hex_ba.Thm_PI_UnitaryGroupMassFormula_CntFormula_RowsMassW_rs_xlam
import Theorems.hex_5d.hex_ec.Thm_PI_UnitaryGroupMassFormula_CntFormula_RowsMassW_rs_prim
import Theorems.hex_38.hex_e9.Thm_PI_UnitaryGroupMassFormula_CntFormula_RowsMassW_rs_mof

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
namespace PI.UnitaryGroupMassFormula.CntFormula.RowsMassW
theorem _root_.solution : LamFlag := by
  intro D u F0 f M hf hM
  exact ⟨rs_z_mem hf hM, rs_xlam hf, rs_prim hf hM, rs_mof hf⟩
end PI.UnitaryGroupMassFormula.CntFormula.RowsMassW
