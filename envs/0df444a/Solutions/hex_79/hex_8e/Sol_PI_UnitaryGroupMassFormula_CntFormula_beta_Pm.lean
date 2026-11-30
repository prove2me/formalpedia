-- Prove2me | solution 1 for PI.UnitaryGroupMassFormula.CntFormula.beta_Pm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T13:10:10.283886+00:00
-- url     : https://prove2.me/submissions/f6ac322e-1c93-473d-b27c-0f1458df53c5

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
theorem _root_.solution (D : Formalism.BasicNotions.D7) (Z : MatZ D) (R : Matrix (Fin (D.R.rS + 1)) (Fin D.R.rS) D.host.E)
    (hR : betaZ D Z * R = 1) : betaZ D Z * Pm D Z R = 0 := by
  unfold Pm
  rw [Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc, hR, Matrix.one_mul, sub_self]
end PI.UnitaryGroupMassFormula.CntFormula
