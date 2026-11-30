-- Prove2me | solution 1 for PI.UnitaryGroupMassFormula.InHHClassFin.hform_span_left
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T03:38:10.792924+00:00
-- url     : https://prove2.me/submissions/7601158e-c43e-4d62-899d-e73940e626fd

import Definitions.hex_62.hex_b8.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_HermitianClassFiniteness_Development
import Definitions.hex_6f.hex_f7.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_HermitianClassFiniteness_HformSumRight
import Theorems.hex_c3.hex_b2.Thm_PI_UnitaryGroupMassFormula_InHHClassFin_hform_add_left
import Theorems.hex_0d.hex_95.Thm_PI_UnitaryGroupMassFormula_InHHClassFin_hform_smul_left
import Theorems.hex_93.hex_24.Thm_PI_UnitaryGroupMassFormula_InHHClassFin_hform_zero_left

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
theorem _root_.solution (σ : I.E →+* I.E) (w : Fin I.n → I.E)
    (hw : ∀ s ∈ S, hform σ I.J s w = 0) :
    ∀ u ∈ Submodule.span I.E S, hform σ I.J u w = 0 := by
  intro u hu
  induction hu using Submodule.span_induction with
  | mem x hx => exact hw x hx
  | zero => exact hform_zero_left _ _ _
  | add x y _ _ hx hy => rw [hform_add_left, hx, hy, add_zero]
  | smul a x _ hx => rw [hform_smul_left, hx, mul_zero]
end PI.UnitaryGroupMassFormula.InHHClassFin
