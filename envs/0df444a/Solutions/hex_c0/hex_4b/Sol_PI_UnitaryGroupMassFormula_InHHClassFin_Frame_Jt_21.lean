-- Prove2me | solution 1 for PI.UnitaryGroupMassFormula.InHHClassFin.Frame.Jt_21
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T17:07:12.575057+00:00
-- url     : https://prove2.me/submissions/e9b3d666-e679-4dfc-8f71-05e2e7bc87ba

import Definitions.hex_62.hex_b8.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_HermitianClassFiniteness_Development
import Definitions.hex_6f.hex_f7.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_HermitianClassFiniteness_HformSumRight
import Theorems.hex_a5.hex_f8.Thm_PI_UnitaryGroupMassFormula_InHHClassFin_hform_span_left
import Theorems.hex_ce.hex_9e.Thm_PI_UnitaryGroupMassFormula_InHHClassFin_hform_swap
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
theorem _root_.solution (fr : Frame I S) : fr.Jt.toBlocks₂₁ = 0 := by
  ext p q
  show fr.Jt (Sum.inr p) (Sum.inl q) = 0
  rw [Frame.Jt_apply, hform_swap, hform_span_left _ _ (fun s hs => fr.orth s hs p) _ (fr.col_span q), map_zero]
end Frame
end PI.UnitaryGroupMassFormula.InHHClassFin
