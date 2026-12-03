-- Prove2me | solution 2 for PI.UnitaryGroupMassFormula.InHHClassFin.Frame.Jt_12
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T05:04:25.022152+00:00
-- url     : https://prove2.me/submissions/eeae2cac-c4e5-45aa-82d1-12cbdfd9b169

import Definitions.hex_62.hex_b8.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_HermitianClassFiniteness_Development
import Definitions.hex_6f.hex_f7.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_HermitianClassFiniteness_HformSumRight
import Theorems.hex_a5.hex_f8.Thm_PI_UnitaryGroupMassFormula_InHHClassFin_hform_span_left
import Theorems.hex_d5.hex_10.Thm_PI_UnitaryGroupMassFormula_InHHClassFin_Frame_Jt_apply

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Matrix Formalism.UG PI.InHHClassFin
open PI PI.UnitaryGroupMassFormula PI.UnitaryGroupMassFormula.InHHClassFin
variable {I : Formalism.MainNotions.S.AutInst} {S : Set (Fin I.n → I.E)}
namespace PI.UnitaryGroupMassFormula.InHHClassFin
namespace Frame
theorem _root_.solution (fr : Frame I S) : fr.Jt.toBlocks₁₂ = 0 := by
  ext p q
  show fr.Jt (Sum.inl p) (Sum.inr q) = 0
  rw [Frame.Jt_apply]
  exact hform_span_left _ _ (fun s hs => fr.orth s hs q) _ (fr.col_span p)
end Frame
end PI.UnitaryGroupMassFormula.InHHClassFin
