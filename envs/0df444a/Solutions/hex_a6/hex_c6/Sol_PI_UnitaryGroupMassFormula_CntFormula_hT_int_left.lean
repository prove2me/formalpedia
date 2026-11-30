-- Prove2me | solution 1 for PI.UnitaryGroupMassFormula.CntFormula.hT_int_left
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T13:10:12.734835+00:00
-- url     : https://prove2.me/submissions/1420e1d6-cb75-4329-8743-7c3990804c95

import Mathlib
import Definitions.hex_8d.hex_cb.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountingFormula_CommonMult
import Definitions.hex_71.hex_91.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountingFormula_HTIntLeft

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
theorem _root_.solution (D : Formalism.BasicNotions.D7) (n : ℤ) (x y : (VS D).V) :
    (VS D).hT ((n : D.host.E) • x) y = (n : D.host.E) * (VS D).hT x y := by
  rw [LinearMap.map_smulₛₗ₂, smul_eq_mul, starRingEnd_apply, star_intCast]
end PI.UnitaryGroupMassFormula.CntFormula
