-- Prove2me | solution 1 for PI.UnitaryGroupMassFormula.CntFormula.RowsMassW.gL_X
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T11:57:59.206341+00:00
-- url     : https://prove2.me/submissions/3afd25c7-acfd-4294-9ba0-3c4b5052b1b1

import Mathlib
import Definitions.hex_f1.hex_3d.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountingFormula_StabFSymmMemPerp
import Definitions.hex_90.hex_bf.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountingFormula_RowClassOfSplit
import Theorems.hex_d6.hex_34.Thm_PI_UnitaryGroupMassFormula_CntFormula_RowsMassW_X_le_perp
import Theorems.hex_a1.hex_ac.Thm_PI_UnitaryGroupMassFormula_CntFormula_RowsMassW_yc_of_perp
import Theorems.hex_2e.hex_1d.Thm_PI_UnitaryGroupMassFormula_CntFormula_RowsMassW_pL_apply
import Theorems.hex_b2.hex_ba.Thm_PI_UnitaryGroupMassFormula_CntFormula_RowsMassW_gL_apply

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
variable {D : D7} {T : D.host.E} {F0 : FlagG (VS D) D.R.rS T}
variable {f f' : Fin D.R.rS → (VS D).V}
variable (σ : WbQ D F0 →ₗ[D.host.E] WbQ D F0) (hf : IsDualF F0 f) (hf' : IsDualF F0 f')
namespace PI.UnitaryGroupMassFormula.CntFormula.RowsMassW
theorem _root_.solution {x : (VS D).V} (hx : x ∈ F0.X) : gL σ hf hf' x = x := by
  have hp : pL hf x = 0 := by
    rw [pL_apply, Submodule.Quotient.mk_eq_zero]
    show x - ycL F0 f x ∈ F0.X
    rw [yc_of_perp (X_le_perp F0 hx), sub_zero]
    exact hx
  rw [gL_apply, hp, map_zero, map_zero, yc_of_perp (X_le_perp F0 hx), yc_of_perp (X_le_perp F0 hx), sub_zero,
    xc_of_X hf hx, add_zero, add_zero]
end PI.UnitaryGroupMassFormula.CntFormula.RowsMassW
