-- Prove2me | solution 2 for P2M_GlobalTheory_T_stTensor__f9ff8552b94f
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-05T23:39:57.025944+00:00
-- url     : https://prove2.me/submissions/73fffbd2-f016-48ea-a9fe-536c60544251

import Mathlib
import Definitions.hex_8f.hex_49.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_StTensor
import Definitions.hex_d3.hex_bd.Def_CompanionTheory_RealGroups_UnitaryAdmissibility_ArchimedeanUnitaryDual_StDefinite
import Definitions.hex_5d.hex_13.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_StTensorStatement
import Theorems.hex_f6.hex_83.Thm_GlobalTheory_AutMult_IsTensorMap_apply
import Theorems.hex_3a.hex_06.Thm_GlobalTheory_CompanionTheory_RestT_stTensor


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CompanionTheory.Rg.Fl
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : StTensor := by
  first | exact @GlobalTheory.CompanionTheory.RestT.stTensor | exact GlobalTheory.CompanionTheory.RestT.stTensor | (intros; apply GlobalTheory.CompanionTheory.RestT.stTensor <;> assumption)
end _root_.GlobalTheory.T
