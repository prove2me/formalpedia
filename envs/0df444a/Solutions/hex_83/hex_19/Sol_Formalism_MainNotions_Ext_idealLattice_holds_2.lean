-- Prove2me | solution 2 for Formalism.MainNotions.Ext.idealLattice_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-02T10:15:25.155295+00:00
-- url     : https://prove2.me/submissions/236d8839-6a21-4d29-a940-de96260103bf

import Definitions.hex_6f.hex_cf.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_UnitTraceSumBounds_IdealLattice
import Mathlib
import Definitions.hex_67.hex_51.Def_Formalism_PeriodIntegrals_HeisMul
import Definitions.hex_d0.hex_bc.Def_Formalism_PeriodIntegrals_HeisNorm
import Definitions.hex_24.hex_f0.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_IdealLattice
import Definitions.hex_a6.hex_70.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_UnitTraceSumBounds_IdealLatticeHolds
import Theorems.hex_24.hex_ee.Thm_ideal_lattice_basis


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.MainNotions Formalism.MainNotions.Ext
namespace Formalism.MainNotions.Ext
theorem _root_.solution : IdealLattice := ideal_lattice_basis
end Formalism.MainNotions.Ext
