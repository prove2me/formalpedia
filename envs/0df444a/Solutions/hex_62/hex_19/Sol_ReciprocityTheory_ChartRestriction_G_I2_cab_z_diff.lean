-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.I2.cab_z_diff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-02T11:29:09.869224+00:00
-- url     : https://prove2.me/submissions/8849b6ed-6b5b-475d-ada6-852159f1c0e7

import Definitions.hex_71.hex_1c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_TranslationZeroModeLift
import Definitions.hex_a7.hex_e7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_ActEMemSpanOmega
import Definitions.hex_d7.hex_55.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_ColAbelA
import Definitions.hex_6f.hex_60.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_ColAbelB
import Definitions.hex_45.hex_21.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_ColAbelC
import Theorems.hex_ce.hex_4e.Thm_ReciprocityTheory_ChartRestriction_G_I2_Col_Hf_eq_inner
import Theorems.hex_b4.hex_05.Thm_ReciprocityTheory_ChartRestriction_G_I2_actE_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] ReciprocityTheory.ChartRestriction.G.I2.actE_apply



set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.I2
open NumberField Complex
noncomputable section
variable {E : Type} [Field E] [NumberField E] {X : PT E}
namespace ReciprocityTheory.ChartRestriction.G.I2
theorem _root_.solution (K : Submodule ℝ (Vsp X.dim)) (k : Fin (Col.dK K)) :
    Differentiable ℂ (fun v => Col.z K k v) := by
  have : (fun v => Col.z K k v) = fun v => innerSL ℂ (Col.e K k) v := by
    funext v; simp only [Col.z]; rw [Col.Hf_eq_inner]; rfl
  rw [this]; exact (innerSL ℂ (Col.e K k)).differentiable
end ReciprocityTheory.ChartRestriction.G.I2
