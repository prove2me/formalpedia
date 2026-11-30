-- Prove2me | solution 1 for ChkDv.c7
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T16:23:23.165056+00:00
-- url     : https://prove2.me/submissions/f6dcb225-9ff2-4f27-9da7-eb06fd57550d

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
theorem _root_.solution : PI.Dv.division_rows_base_level → PI.Dv.GLatProj → PI.Dv.GLatHerm → Formalism.MainNotions.PrimeDegreeVariant.division_rows_rational_lattice :=
  fun a g gh K _ _ _ _ _ G _ _ T A ρ h hs hg hh hc hd =>
    a K A _ _ h hs (g K G (toT T) A ρ hg) (gh K G (toT T) A ρ h hs hh).1 ((gh K G (toT T) A ρ h hs hh).2 hc) hd
end ChkDv
