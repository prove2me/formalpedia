-- Prove2me | solution 1 for PI.UnitaryGroupMassFormula.CntFormula.hFz
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T15:32:59.292003+00:00
-- url     : https://prove2.me/submissions/f1656710-7eac-457e-b88a-18fdc2c69506

import Mathlib
import Definitions.hex_78.hex_b3.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountingFormula_DefFinWOf
import Definitions.hex_8b.hex_d1.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountPositivity_CardLeOfNegFamily
import Definitions.hex_2d.hex_49.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountingFormula_WeightPositive
import Theorems.hex_bf.hex_4a.Thm_PI_UnitaryGroupMassFormula_CntFormula_hswap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.UnitaryGroupMassFormula PI.UnitaryGroupMassFormula.CntFormula
open NumberField Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.CntLocal
open Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace PI.UnitaryGroupMassFormula.CntFormula
theorem _root_.solution (D : Formalism.BasicNotions.D7) (i : Fin D.R.rS) : (VS D).hT (D.sp.hypF i) D.sp.zm = 0 := by
  rw [hswap, (D.sp.hyp_orthz i).2, star_zero]
end PI.UnitaryGroupMassFormula.CntFormula
