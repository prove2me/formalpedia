-- Prove2me | solution 1 for Formalism.L2.CMDatumFamilyClass.c2sa
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T18:16:16.81928+00:00
-- url     : https://prove2.me/submissions/589ecaa7-d830-4ee9-b06e-a4edb0096b90

import Definitions.hex_a2.hex_86.Def_Formalism_LocalToGlobal_ClassS
import Definitions.hex_ab.hex_60.Def_Formalism_LocalToGlobal_UnitaryNorms_DefsDatum
import Definitions.hex_32.hex_8d.Def_Formalism_LocalToGlobal_UnitaryNorms_DatumS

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
theorem _root_.solution {eps : ℝ} {Fm : FamP eps} (h : CMDatumFamilyClass Fm) : LinkedFamiliesAligned Fm := h.1
end CMDatumFamilyClass
end Formalism.L2
