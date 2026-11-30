-- Prove2me | solution 1 for PositivityTheory.Rg.Cz.PStepFormula.rot_nat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-25T11:45:16.247313+00:00
-- url     : https://prove2.me/submissions/0ad56fdf-b9bb-4523-b7dc-28bcd8b4a5b6

import Definitions.hex_f3.hex_33.Def_Development_WeilBound_RepresentationTheoryGL_CasimirAlgebra_TensorRelationsGL_LiftCommEAt
import Definitions.hex_f0.hex_02.Def_Development_WeilBound_RepresentationTheoryGL_CasimirAlgebra_TensorRelationsGL_PStepFormulaA
import Theorems.hex_2d.hex_ee.Thm_PositivityTheory_Rg_Cz_lift_apply
import Theorems.hex_ce.hex_90.Thm_PositivityTheory_Rg_Cz_pm_apply
import Theorems.hex_9d.hex_d9.Thm_PositivityTheory_Rg_Cz_pm_one
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] PositivityTheory.Rg.Cz.lift_apply
attribute [local simp] PositivityTheory.Rg.Cz.pm_apply
attribute [local simp] PositivityTheory.Rg.Cz.pm_one



set_option autoImplicit false
noncomputable section
open Formalism.REAL Matrix
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Cz
open PositivityTheory.Rg.Cz.PStepFormula
variable {n : ℕ} {M : Type} [AddCommGroup M] [Module ℂ M]
namespace PositivityTheory.Rg.Cz.PStepFormula
theorem _root_.solution (i : Fin n) (h : (i : ℕ) < 1 + n) : rot n ⟨i, h⟩ = Fin.natAdd 1 i := by
  apply Fin.ext; simp [rot, i.2]; omega
end PositivityTheory.Rg.Cz.PStepFormula
