-- Prove2me | solution 1 for Formalism.L2.CMDatumFamilyClass.c2s
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T18:02:08.395309+00:00
-- url     : https://prove2.me/submissions/6542527c-4a61-4403-8ba7-14b92f7b0d7a

import Definitions.hex_a2.hex_86.Def_Formalism_LocalToGlobal_ClassS
import Definitions.hex_ab.hex_60.Def_Formalism_LocalToGlobal_UnitaryNorms_DefsDatum
import Definitions.hex_32.hex_8d.Def_Formalism_LocalToGlobal_UnitaryNorms_DatumS
import Theorems.hex_77.hex_2a.Thm_Formalism_L2_LinkedFamiliesAligned_c2s
import Theorems.hex_42.hex_54.Thm_Formalism_L2_LinkedFamiliesOneLevel_c2s


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions
open Formalism Formalism.L2
namespace Formalism.L2
namespace CMDatumFamilyClass
theorem _root_.solution {eps : ℝ} {Fm : FamP eps} (h : CMDatumFamilyClass Fm) : LinkedFamiliesLevelClass Fm := h.1.c2s
end CMDatumFamilyClass
end Formalism.L2
