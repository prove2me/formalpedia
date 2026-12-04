-- Prove2me | solution 1 for Formalism.L2.KerInert.Loc.resV_neg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T01:20:40.609283+00:00
-- url     : https://prove2.me/submissions/f2df9667-9ed1-49f3-9bac-7ccc8fd10706

import Definitions.hex_fe.hex_db.Def_Formalism_LocalToGlobal_InertKernelTheory_StatementLoc
import Definitions.hex_fc.hex_19.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_LocalLevelIsKOneAtT

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.MainNotions.G Formalism.MainNotions.FormalGroupSystem Formalism.L2.PairingIndexBounds.PowerSeriesNecessity
open Formalism Formalism.L2 Formalism.L2.KerInert Formalism.L2.KerInert.Loc
variable {ι κ R : Type} [CommRing R]
namespace Formalism.L2.KerInert.Loc
theorem _root_.solution (f : κ → ι) (a : MvPowerSeries ι R) : resV f (-a) = -resV f a := rfl
end Formalism.L2.KerInert.Loc
