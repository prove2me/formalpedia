-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.I2.cab_norm_wmap_xi
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-02T11:36:39.670943+00:00
-- url     : https://prove2.me/submissions/daa7da19-58e5-432c-a4f6-530161095ce5

import Definitions.hex_71.hex_1c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_TranslationZeroModeLift
import Definitions.hex_a7.hex_e7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_ActEMemSpanOmega
import Definitions.hex_d7.hex_55.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_ColAbelA
import Definitions.hex_6f.hex_60.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_ColAbelB
import Definitions.hex_45.hex_21.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_ColAbelC
import Theorems.hex_09.hex_3c.Thm_ReciprocityTheory_ChartRestriction_G_I2_cab_z_xi
import Theorems.hex_c5.hex_7a.Thm_ReciprocityTheory_ChartRestriction_G_I2_Col_norm_wmap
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
theorem _root_.solution {I : Submodule ℤ (Vsp X.dim)} (hK : ∀ a ∈ IR I, ∀ b ∈ IR I, (Hf a b).im = 0)
    {ξ : Vsp X.dim} (hξ : ∀ a ∈ I, Hf ξ a = 0) :
    ‖Col.wmap (IR I) ξ‖ = ‖ξ‖ := by
  have hp1 : Col.p1 (IR I) ξ = 0 := by
    simp [Col.p1, cab_z_xi hξ]
  rw [Col.norm_wmap hK, Col.p2, hp1, sub_zero]
end ReciprocityTheory.ChartRestriction.G.I2
