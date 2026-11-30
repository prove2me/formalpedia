-- Prove2me | solution 1 for PI.UnitaryGroupMassFormula.CntFormula.RowsMassW.gL_isom
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T12:54:03.194535+00:00
-- url     : https://prove2.me/submissions/5fb4fa8b-ae87-4185-9226-63f31ec70298

import Mathlib
import Definitions.hex_f1.hex_3d.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountingFormula_StabFSymmMemPerp
import Definitions.hex_90.hex_bf.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountingFormula_RowClassOfSplit
import Theorems.hex_a7.hex_c7.Thm_PI_UnitaryGroupMassFormula_CntFormula_RowsMassW_hX_X
import Theorems.hex_9c.hex_f3.Thm_PI_UnitaryGroupMassFormula_CntFormula_RowsMassW_hX_perp
import Theorems.hex_b5.hex_05.Thm_PI_UnitaryGroupMassFormula_CntFormula_RowsMassW_hperp_X
import Theorems.hex_4d.hex_5f.Thm_PI_UnitaryGroupMassFormula_CntFormula_RowsMassW_xc_mem_X
import Theorems.hex_66.hex_eb.Thm_PI_UnitaryGroupMassFormula_CntFormula_RowsMassW_hT_split
import Theorems.hex_2e.hex_1d.Thm_PI_UnitaryGroupMassFormula_CntFormula_RowsMassW_pL_apply
import Theorems.hex_c6.hex_31.Thm_PI_UnitaryGroupMassFormula_CntFormula_RowsMassW_iotaL_perp
import Theorems.hex_f7.hex_81.Thm_PI_UnitaryGroupMassFormula_CntFormula_RowsMassW_iotaL_hT
import Theorems.hex_a0.hex_19.Thm_PI_UnitaryGroupMassFormula_CntFormula_RowsMassW_gL_sub_yc
import Theorems.hex_9a.hex_e1.Thm_PI_UnitaryGroupMassFormula_CntFormula_RowsMassW_gL_xc
import Theorems.hex_ab.hex_9d.Thm_PI_UnitaryGroupMassFormula_CntFormula_RowsMassW_hX_gL
import Theorems.hex_0f.hex_f4.Thm_PI_UnitaryGroupMassFormula_CntFormula_RowsMassW_hWb_mk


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
theorem _root_.solution (hσ : ∀ m m', hWb D F0 (σ m) (σ m') = hWb D F0 m m') (v w : (VS D).V) :
    (VS D).hT (gL σ hf hf' v) (gL σ hf hf' w) = (VS D).hT v w := by
  rw [hT_split hf' (gL σ hf hf' v) (gL σ hf hf' w), hT_split hf v w, gL_sub_yc, gL_sub_yc, gL_xc, gL_xc,
    hX_gL σ hf hf' (xc_mem_X _), hX_gL σ hf hf' (xc_mem_X _)]
  congr 2
  have h1 := hX_X F0 (xc_mem_X (f := f) (v - ycL F0 f v)) (xc_mem_X (f := f) (w - ycL F0 f w))
  have h2 := hX_perp F0 (xc_mem_X (f := f) (v - ycL F0 f v)) (iotaL_perp hf' (σ (pL hf w)))
  have h3 := hperp_X F0 (iotaL_perp hf' (σ (pL hf v))) (xc_mem_X (f := f) (w - ycL F0 f w))
  rw [map_add, map_add, LinearMap.add_apply, LinearMap.add_apply, h1, h2, h3, iotaL_hT, hσ,
    pL_apply, pL_apply, hWb_mk]
  ring
end PI.UnitaryGroupMassFormula.CntFormula.RowsMassW
