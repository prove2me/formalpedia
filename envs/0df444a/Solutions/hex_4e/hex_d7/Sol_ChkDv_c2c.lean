-- Prove2me | solution 1 for ChkDv.c2c
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T16:23:16.596093+00:00
-- url     : https://prove2.me/submissions/a985f889-7a1e-46e0-af4d-194d351810e9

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
theorem _root_.solution : PI.Dv.ProjC → PI.Dv.GLatProj → Formalism.MainNotions.PrimeDegreeVariant.kernel_index_full_lattice :=
  fun a g K _ _ _ _ G _ _ T A ρ h => a K A _ _ (g K G (toT T) A ρ h)
end ChkDv
