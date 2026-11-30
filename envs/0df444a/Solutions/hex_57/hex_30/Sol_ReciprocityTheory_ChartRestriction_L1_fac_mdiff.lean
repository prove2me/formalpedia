-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.L1.fac_mdiff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-25T13:48:58.11253+00:00
-- url     : https://prove2.me/submissions/c5b37c9c-52ad-4dfc-a8c9-65bd304d6a5f

import Mathlib
import Definitions.hex_64.hex_f7.Def_ReciprocityTheory_ReductiveGroups_UnramifiedIntegrals_ModDefs
import Definitions.hex_36.hex_9a.Def_ReciprocityTheory_ReductiveGroups_UnramifiedIntegrals_ModBasic
import Definitions.hex_d8.hex_0b.Def_ReciprocityTheory_ReductiveGroups_UnramifiedIntegrals_ModGmSlash
import Definitions.hex_f6.hex_83.Def_ReciprocityTheory_ReductiveGroups_UnramifiedIntegrals_ModGmForm
import Theorems.hex_7c.hex_19.Thm_ReciprocityTheory_ChartRestriction_L1_IsMF_mdiff
import Theorems.hex_f2.hex_ab.Thm_ReciprocityTheory_ChartRestriction_L1_mdiff_comp_pt
import Theorems.hex_65.hex_52.Thm_ReciprocityTheory_ChartRestriction_L1_IsMF_mul
import Theorems.hex_d2.hex_9a.Thm_ReciprocityTheory_ChartRestriction_L1_IsMF_sub
import Theorems.hex_0c.hex_ec.Thm_ReciprocityTheory_ChartRestriction_L1_isMF_AA
import Theorems.hex_a7.hex_e1.Thm_ReciprocityTheory_ChartRestriction_L1_isMF_DD


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators Classical UpperHalfPlane MatrixGroups CongruenceSubgroup Manifold
open ModularForm EisensteinSeries ModularFormClass UpperHalfPlane Formalism.L2.Th1.CM
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.L1
namespace ReciprocityTheory.ChartRestriction.L1
theorem _root_.solution {t : ℕ × ℕ × ℕ} (ht : 0 < t.1 ∧ 0 < t.2.2) : MDiff (fac t) := by
  have hA := isMF_AA.mdiff
  have hD := isMF_DD.mdiff
  exact (hA.mul (mdiff_comp_pt ht.1 ht.2 t.2.1 hD)).sub ((mdiff_comp_pt ht.1 ht.2 t.2.1 hA).mul hD)
end ReciprocityTheory.ChartRestriction.L1
