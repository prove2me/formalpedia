-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.I2.ZM.norm_orthProj_add_sq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-02T12:14:34.933154+00:00
-- url     : https://prove2.me/submissions/2200f86d-3669-43f0-9e8d-689fa1157788

import Definitions.hex_b9.hex_ed.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_ZeroModeAddRealDirection
import Definitions.hex_c9.hex_96.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_ThetaSectionPointwiseNormSqEq
import Theorems.hex_6e.hex_26.Thm_ReciprocityTheory_ChartRestriction_G_I2_Col_Hf_add_l
import Theorems.hex_b2.hex_80.Thm_ReciprocityTheory_ChartRestriction_G_I2_Col_Hf_add_r
import Theorems.hex_86.hex_2b.Thm_ReciprocityTheory_ChartRestriction_G_I2_Col_Hf_self_re
import Theorems.hex_ba.hex_05.Thm_ReciprocityTheory_ChartRestriction_G_I2_Col_Hf_swap
import Theorems.hex_20.hex_db.Thm_ReciprocityTheory_ChartRestriction_G_I2_DimC_Hf_swap
import Theorems.hex_72.hex_c5.Thm_ReciprocityTheory_ChartRestriction_G_I2_Hf_self_re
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
theorem _root_.solution (v γ : Vsp X.dim) :
    ‖p2 (IR I) v + p2 (IR I) γ‖ ^ 2 = ‖p2 (IR I) v‖ ^ 2 + 2 * (Hf (p2 (IR I) v) (p2 (IR I) γ)).re +
      ‖p2 (IR I) γ‖ ^ 2 := by
  rw [← Hf_self_re, ← Hf_self_re, ← Hf_self_re, Hf_add_l, Hf_add_r, Hf_add_r,
    Hf_swap (p2 (IR I) γ) (p2 (IR I) v)]
  simp only [Complex.add_re, Complex.conj_re]
  ring
end ReciprocityTheory.ChartRestriction.G.I2.ZM
