-- Prove2me | solution 1 for GlobalTheory.T.HomCategory
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T16:10:14.809848+00:00
-- url     : https://prove2.me/submissions/1e381fbc-563d-48c7-8d77-604cca94414f

import Mathlib
import Definitions.hex_07.hex_9c.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_HomCategory
import Definitions.hex_f9.hex_c7.Def_CompanionTheory_HarishChandraModules_BesselParameterIntegrals_SmoothCyclicVectors_SmoothCyc
import Definitions.hex_a2.hex_65.Def_CompanionTheory_AutomorphicTheory_ZuckermanCommutation_ZuckermanFunctors_IsSimpleFam
import Definitions.hex_5f.hex_63.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_HomCategoryStatement
import Theorems.hex_ec.hex_b1.Thm_CompanionTheory_D_Upq_Sm_IsSm_apply
import Theorems.hex_8f.hex_ef.Thm_GlobalTheory_CompanionTheory_ZuckHomCat_homCat


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CompanionTheory.Zuck BranchingSupport Matrix Finset
open scoped InnerProductSpace Kronecker
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : HomCat := by
  first | exact @GlobalTheory.CompanionTheory.ZuckHomCat.homCat | exact GlobalTheory.CompanionTheory.ZuckHomCat.homCat | (intros; apply GlobalTheory.CompanionTheory.ZuckHomCat.homCat <;> assumption)
end _root_.GlobalTheory.T
