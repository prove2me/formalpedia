-- Prove2me | solution 1 for GlobalTheory.T.TensorPowerIntegral
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T09:08:04.181959+00:00
-- url     : https://prove2.me/submissions/7fe8b10f-5a27-4796-92ca-2507addaa703

import Mathlib
import Definitions.hex_de.hex_2f.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_TensorPowerIntegral
import Definitions.hex_a2.hex_65.Def_CompanionTheory_AutomorphicTheory_ZuckermanCommutation_ZuckermanFunctors_IsSimpleFam
import Definitions.hex_19.hex_92.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_TensorPowerIntegralStatement
import Theorems.hex_ec.hex_b1.Thm_CompanionTheory_D_Upq_Sm_IsSm_apply
import Theorems.hex_b1.hex_5a.Thm_GlobalTheory_CompanionTheory_ZuckTens_okTens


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
theorem _root_.solution : OKTens := by
  first | exact @GlobalTheory.CompanionTheory.ZuckTens.okTens | exact GlobalTheory.CompanionTheory.ZuckTens.okTens | (intros; apply GlobalTheory.CompanionTheory.ZuckTens.okTens <;> assumption)
end _root_.GlobalTheory.T
