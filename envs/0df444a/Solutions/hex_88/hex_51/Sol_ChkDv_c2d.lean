-- Prove2me | solution 1 for ChkDv.c2d
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T16:23:17.671966+00:00
-- url     : https://prove2.me/submissions/b880950e-42d2-44a5-b1bb-5de3d04cf6f4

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
theorem _root_.solution : PI.Dv.gram_det_kernel_base_level → PI.Dv.GLatProj → PI.Dv.GLatHerm → Formalism.MainNotions.PrimeDegreeVariant.gram_det_kernel_dual_lattice :=
  fun a g gh K _ _ _ _ G _ _ T A ρ h hs hg hh =>
    a K A _ _ h hs (g K G (toT T) A ρ hg) (gh K G (toT T) A ρ h hs hh).1
end ChkDv
