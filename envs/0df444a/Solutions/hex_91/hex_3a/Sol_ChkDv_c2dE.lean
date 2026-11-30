-- Prove2me | solution 1 for ChkDv.c2dE
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T16:23:19.286146+00:00
-- url     : https://prove2.me/submissions/8cd6f176-ac58-445b-ba53-44f262582178

import Definitions.hex_a8.hex_ba.Def_Formalism_SharpRestriction_Divisibility_PrimeDegreeVariant
import Definitions.hex_8f.hex_89.Def_Formalism_PeriodIntegrals_DivisionRowsRationalLattice
import Definitions.hex_c2.hex_f1.Def_Formalism_PeriodIntegrals_ExplicitFormulaCounts_DvConv

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ChkDv
open Formalism.BasicNotions
namespace ChkDv
theorem _root_.solution : PI.Dv.gram_det_kernel_base_level ↔ Formalism.MainNotions.PrimeDegreeVariant.gram_det_kernel_base_level := Iff.rfl
end ChkDv
