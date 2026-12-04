-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.L1.jUnram
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T10:33:01.667481+00:00
-- url     : https://prove2.me/submissions/d7a6b144-df2e-4cc7-9f00-ddb028594495

import Mathlib
import Definitions.hex_dd.hex_44.Def_ReciprocityTheory_ReductiveGroups_UnramifiedIntegrals_ModGDefs
import Definitions.hex_cb.hex_27.Def_ReciprocityTheory_ReductiveGroups_UnramifiedIntegrals_Interface
import Definitions.hex_14.hex_6b.Def_ReciprocityTheory_ReductiveGroups_UnramifiedIntegrals_ModGBasic
import Definitions.hex_44.hex_59.Def_ReciprocityTheory_ReductiveGroups_UnramifiedIntegrals_IsIntegralOfRoot
import Definitions.hex_15.hex_98.Def_ReciprocityTheory_ReductiveGroups_UnramifiedIntegrals_ModFixJ
import Definitions.hex_8e.hex_ec.Def_ReciprocityTheory_ReductiveGroups_UnramifiedIntegrals_ModInertKur
import Definitions.hex_35.hex_97.Def_ReciprocityTheory_ReductiveGroups_UnramifiedIntegrals_ModJUnram
import Theorems.hex_e4.hex_bb.Thm_ReciprocityTheory_ChartRestriction_L1_cm1
import Theorems.hex_75.hex_8b.Thm_ReciprocityTheory_ChartRestriction_L1_exists_Om
import Theorems.hex_d3.hex_de.Thm_ReciprocityTheory_ChartRestriction_L1_fixJ
import Theorems.hex_a2.hex_aa.Thm_ReciprocityTheory_ChartRestriction_L1_inertKur
import Theorems.hex_94.hex_97.Thm_ReciprocityTheory_ChartRestriction_L1_inertiaEl_mem_hilbert


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators Classical UpperHalfPlane
open NumberField IsDedekindDomain Formalism.L2.Th1.CM Neutral.HilbertClassField
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.L1
namespace ReciprocityTheory.ChartRestriction.L1
theorem _root_.solution (hH : _root_.Neutral.HilbertClassField.Statement) (hC : ChebOmSt) : JUnram := by
  intro d L hsf hd hL l _ hl hld ι
  obtain ⟨x, hx, -⟩ := exists_Om d (cm1 d L hsf hd hL)
  rw [← hx]
  exact inertKur (by omega) hld ι x fun σ hσ => fixJ hH hC hsf hd hL x hx σ (inertiaEl_mem_hilbert hσ)
end ReciprocityTheory.ChartRestriction.L1
