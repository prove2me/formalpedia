-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.I2.zeroMode_mem_sections
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-02T12:14:31.236645+00:00
-- url     : https://prove2.me/submissions/ae0b40c7-70d0-484c-a5dd-f3c6d106f21d

import Definitions.hex_66.hex_49.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_ZeroModeAddLattice
import Definitions.hex_b9.hex_ed.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_ZeroModeAddRealDirection
import Theorems.hex_d8.hex_b0.Thm_ReciprocityTheory_ChartRestriction_G_I2_ZM_zeroMode_differentiable
import Theorems.hex_70.hex_3a.Thm_ReciprocityTheory_ChartRestriction_G_I2_ZM_proj_two_embedding
import Theorems.hex_15.hex_39.Thm_ReciprocityTheory_ChartRestriction_G_I2_ZM_jj_differentiable
import Theorems.hex_0f.hex_34.Thm_P2M_ReciprocityTheory_ChartRestriction_G_I2_Col_jj_wmap__b94ff5905b0f
import Theorems.hex_fb.hex_b4.Thm_ReciprocityTheory_ChartRestriction_G_I2_Col_Hf_wmap
import Theorems.hex_80.hex_8e.Thm_ReciprocityTheory_ChartRestriction_G_I2_Col_YB_ka
import Theorems.hex_12.hex_84.Thm_ReciprocityTheory_ChartRestriction_G_I2_Col_YB_lat
import Theorems.hex_95.hex_8c.Thm_ReciprocityTheory_ChartRestriction_G_I2_Col_hK_of
import Theorems.hex_41.hex_0c.Thm_ReciprocityTheory_ChartRestriction_G_I2_Col_jj_add
import Theorems.hex_31.hex_05.Thm_ReciprocityTheory_ChartRestriction_G_I2_Col_proj_one_mem_realSpan
import Theorems.hex_a4.hex_61.Thm_ReciprocityTheory_ChartRestriction_G_I2_Col_wmap_jj
import Theorems.hex_21.hex_86.Thm_ReciprocityTheory_ChartRestriction_G_I2_ZM_zeroMode_add_lattice
import Theorems.hex_a6.hex_23.Thm_ReciprocityTheory_ChartRestriction_G_I2_ZM_zeroMode_add_realSpan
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
open NumberField MeasureTheory Col Topology
noncomputable section
variable {E : Type} [Field E] [NumberField E]
open ZM
namespace ReciprocityTheory.ChartRestriction.G.I2
theorem _root_.solution [IsCMField E] {X : PT E} {DF : ℕ} {P : Par X DF}
    {I : Submodule ℤ (Vsp X.dim)} (hI : IsSplit P I) (hP : Ext.PackingCount)
    {s : (Fin 1 → Vsp X.dim) → ℂ} (hs : s ∈ X.Sec 1 1) :
    ZM.zmB hI s ∈ (Col.YB hI hP 1).Sec 1 := by
  have hK := hK_of hI
  refine ⟨(zeroMode_differentiable hI hs).comp jj_differentiable, fun γ hγ t => ?_⟩
  obtain ⟨x, hx, rfl⟩ := mem_GB.1 ((YB_lat hI hP 1).1 hγ)
  simp only [zmB]
  rw [jj_add, jj_wmap' hK]
  have hp1 : p1 (IR I) x ∈ IR I := proj_one_mem_realSpan hx
  rw [← zeroMode_add_realSpan hI hs (jj (IR I) t + p2 (IR I) x) hp1,
    show jj (IR I) t + p2 (IR I) x + p1 (IR I) x = jj (IR I) t + x by rw [p2]; abel]
  rw [zeroMode_add_lattice hI hs hx, proj_two_embedding, YB_ka hI hP 1 hx, pow_one]
  have h1 : Hf t (wmap (IR I) x) = Hf (jj (IR I) t) (p2 (IR I) x) := by
    conv_lhs => rw [← wmap_jj (IR I) t]
    rw [Hf_wmap hK, proj_two_embedding]
  have h2 : Hf (wmap (IR I) x) (wmap (IR I) x) = Hf (p2 (IR I) x) (p2 (IR I) x) := Hf_wmap hK x x
  simp only [Nat.cast_one, one_mul]
  rw [h1, h2]
end ReciprocityTheory.ChartRestriction.G.I2
