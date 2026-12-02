-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.I2.ZM.norm_uc_sq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-02T12:19:15.496051+00:00
-- url     : https://prove2.me/submissions/082006cb-605e-4d96-ac15-a382cd87d58e

import Definitions.hex_b9.hex_ed.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_ZeroModeAddRealDirection
import Definitions.hex_c9.hex_96.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_ThetaSectionPointwiseNormSqEq
import Theorems.hex_26.hex_bb.Thm_ReciprocityTheory_ChartRestriction_G_I2_ZM_z_uc
import Theorems.hex_95.hex_8c.Thm_ReciprocityTheory_ChartRestriction_G_I2_Col_hK_of
import Theorems.hex_30.hex_04.Thm_ReciprocityTheory_ChartRestriction_G_I2_Col_norm_sq_decomp
import Theorems.hex_0a.hex_ba.Thm_ReciprocityTheory_ChartRestriction_G_I2_Col_proj_two_of_mem
import Theorems.hex_6e.hex_6e.Thm_ReciprocityTheory_ChartRestriction_G_I2_Col_uc_mem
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
theorem _root_.solution (hI : IsSplit P I) (v : Vsp X.dim) :
    ‖uc (IR I) v‖ ^ 2 = ∑ k, (z (IR I) k v).im ^ 2 := by
  have hK := hK_of hI
  rw [norm_sq_decomp hK, proj_two_of_mem hK (uc_mem _ v), norm_zero]
  simp only [z_uc hI, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  ring
end ReciprocityTheory.ChartRestriction.G.I2.ZM
