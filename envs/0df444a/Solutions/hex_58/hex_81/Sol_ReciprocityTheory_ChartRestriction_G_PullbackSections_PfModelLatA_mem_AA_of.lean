-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.PullbackSections.PfModelLatA.mem_AA_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T14:42:28.053893+00:00
-- url     : https://prove2.me/submissions/cfe6d734-1f0e-4188-bffa-1078b91c7b71

import Definitions.hex_f2.hex_1e.Def_Formalism_LocalToGlobal_ProjectiveLattices_HostInt
import Definitions.hex_b0.hex_49.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_Signature
import Definitions.hex_3b.hex_95.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_HolomorphicFamilies_ModelLatA
import Theorems.hex_68.hex_2e.Thm_ReciprocityTheory_ChartRestriction_G_PullbackSections_PfModelLatA_mem_one_of_int
import Theorems.hex_73.hex_95.Thm_Formalism_L2_Pj_AA_ne_zero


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
theorem _root_.solution (hP : FactPrincipalDatum) (D : D7) {w : D.host.E}
    (hw : ∀ b ∈ D.host.AA⁻¹, IsIntegral ℤ (b * w)) : w ∈ D.host.AA := by
  have hle : spanSingleton (nonZeroDivisors (𝓞 D.host.E)) w * D.host.AA⁻¹ ≤ 1 := by
    rw [mul_le]
    intro i hi j hj
    obtain ⟨c, rfl⟩ := (mem_spanSingleton _).1 hi
    rw [smul_mul_assoc, mul_comm w j]
    exact mem_coe.1 (Submodule.smul_mem _ c (mem_coe.2 (mem_one_of_int D (hw j hj))))
  have h2 := mul_le_mul_left hle D.host.AA
  rw [mul_assoc, inv_mul_cancel₀ (AA_ne_zero hP D), mul_one, one_mul] at h2
  exact h2 (mem_spanSingleton_self _ w)
end ReciprocityTheory.ChartRestriction.G.PullbackSections.PfModelLatA
