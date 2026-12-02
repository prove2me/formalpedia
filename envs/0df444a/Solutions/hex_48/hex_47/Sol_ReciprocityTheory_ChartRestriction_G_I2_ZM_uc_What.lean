-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.I2.ZM.uc_What
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-02T12:38:07.565323+00:00
-- url     : https://prove2.me/submissions/d16f4c61-4631-43db-833b-468956147668

import Definitions.hex_07.hex_a4.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_PointNormSqNonnegQuotient
import Definitions.hex_2a.hex_56.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_CubeSplit
import Theorems.hex_fc.hex_89.Thm_ReciprocityTheory_ChartRestriction_G_I2_ZM_uc_rsmul
import Theorems.hex_ee.hex_bd.Thm_ReciprocityTheory_ChartRestriction_G_I2_ZM_uc_sum
import Theorems.hex_fe.hex_e3.Thm_ReciprocityTheory_ChartRestriction_G_I2_Col_uc_Ip
import Theorems.hex_e7.hex_37.Thm_ReciprocityTheory_ChartRestriction_G_I2_Col_uc_add
import Theorems.hex_e1.hex_c9.Thm_ReciprocityTheory_ChartRestriction_G_I2_dim


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.I2
open NumberField MeasureTheory Col
noncomputable section
variable {E : Type} [Field E] [NumberField E]
open ReciprocityTheory.ChartRestriction.G.I2.ZM
variable [IsCMField E] {X : PT E} {DF : ℕ} {P : Par X DF} {I : Submodule ℤ (Vsp X.dim)}
namespace ReciprocityTheory.ChartRestriction.G.I2.ZM
theorem _root_.solution (hI : IsSplit P I) (hP : Ext.PackingCount) (a r) :
    uc (IR I) (What hI hP a r) = ∑ j, a j • uc (IR I) (cp hI j) := by
  have h0 : ∀ l, uc (IR I) (cpp hI hP l) = 0 := fun l => uc_Ip (cpp_mem hI hP l)
  simp only [What, uc_add, uc_sum, uc_rsmul, h0, smul_zero, Finset.sum_const_zero, add_zero]
end ReciprocityTheory.ChartRestriction.G.I2.ZM
