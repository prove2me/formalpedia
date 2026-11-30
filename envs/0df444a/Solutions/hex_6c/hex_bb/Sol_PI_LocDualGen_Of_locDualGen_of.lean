-- Prove2me | solution 1 for PI.LocDualGen.Of.locDualGen_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-25T10:22:30.54293+00:00
-- url     : https://prove2.me/submissions/60c1e33c-7356-430a-b7c2-a5eca0e76e68

import Mathlib
import Definitions.hex_0e.hex_74.Def_Formalism_PeriodIntegrals_LocDualGen
import Definitions.hex_b1.hex_26.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalDualGenerator_PsiTower
import Definitions.hex_dc.hex_eb.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalDualGenerator_AddCharKernel
import Definitions.hex_26.hex_50.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalDualGenerator_FpDual
import Definitions.hex_69.hex_a4.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalDualGenerator_EpSelfDual
import Definitions.hex_df.hex_3e.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalDualGenerator_LocDualGenOf
import Theorems.hex_2e.hex_47.Thm_PI_LocDualGen_EpG_quadraticSelfDual
import Theorems.hex_e2.hex_c8.Thm_PI_LocDualGen_FpD_existsDifferentGenerator
import Theorems.hex_51.hex_8d.Thm_PI_LocDualGen_Psi_addCharKernel
import Theorems.hex_f5.hex_bf.Thm_PI_LocDualGen_Top_stmt_of


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PI PI.LocDualGen PI.LocDualGen.Of
namespace PI.LocDualGen.Of
theorem _root_.solution (h : PI.LocDualGen.W.FpDualUnram) : PI.LocDualGen.Stmt :=
  PI.LocDualGen.Top.stmt_of PI.LocDualGen.Psi.addCharKernel PI.LocDualGen.FpD.existsDifferentGenerator h
    PI.LocDualGen.EpG.quadraticSelfDual
end PI.LocDualGen.Of
