-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.PullbackSections.PfModelLatA.int_of_mul_Dinv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T14:46:21.227489+00:00
-- url     : https://prove2.me/submissions/3b8d3d27-b3f2-4817-a949-93f932dde5a2

import Definitions.hex_f2.hex_1e.Def_Formalism_LocalToGlobal_ProjectiveLattices_HostInt
import Definitions.hex_b0.hex_49.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_Signature
import Definitions.hex_3b.hex_95.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_HolomorphicFamilies_ModelLatA
import Theorems.hex_b4.hex_31.Thm_ReciprocityTheory_ChartRestriction_G_PullbackSections_PfModelLatA_int_of_mem_one

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.PullbackSections ReciprocityTheory.ChartRestriction.G.PullbackSections.PfModelLatA
open NumberField Formalism.BasicNotions Formalism.L2.Pj ReciprocityTheory.ChartRestriction.G.FD FractionalIdeal
variable {r : ℕ}
namespace ReciprocityTheory.ChartRestriction.G.PullbackSections.PfModelLatA
theorem _root_.solution (D : D7) {w : D.host.E} (hw : ∀ u ∈ Dinv D, w * u ∈ Dinv D) : IsIntegral ℤ w := by
  have h0 : Dinv D ≠ 0 := dual_ne_zero ℤ ℚ one_ne_zero
  have hle : spanSingleton (nonZeroDivisors (𝓞 D.host.E)) w * Dinv D ≤ Dinv D := by
    rw [mul_le]
    intro i hi j hj
    obtain ⟨c, rfl⟩ := (mem_spanSingleton _).1 hi
    rw [smul_mul_assoc]
    exact mem_coe.1 (Submodule.smul_mem _ c (mem_coe.2 (hw j hj)))
  have h2 := mul_le_mul_left hle (Dinv D)⁻¹
  rw [mul_assoc, mul_inv_cancel₀ h0, mul_one] at h2
  exact int_of_mem_one D (h2 (mem_spanSingleton_self _ w))
end ReciprocityTheory.ChartRestriction.G.PullbackSections.PfModelLatA
