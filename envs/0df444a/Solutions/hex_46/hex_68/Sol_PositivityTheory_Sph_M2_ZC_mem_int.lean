-- Prove2me | solution 1 for PositivityTheory.Sph.M2.ZC.mem_int
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T14:16:03.846399+00:00
-- url     : https://prove2.me/submissions/ccbcea02-8b18-4d10-832f-3c9c68d1ede7

import Definitions.hex_ce.hex_b4.Def_Development_WeilBound_ThetaLifts_SphericalLattices_LocCommSt
import Definitions.hex_be.hex_da.Def_Development_WeilBound_ThetaLifts_SphericalLattices_IndexComapOfCover

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.Sph PositivityTheory.Sph.M2 PositivityTheory.Sph.M2.ZC
open Matrix Formalism.UG
variable {L : Type} [Field L] [Valued L (WithZero (Multiplicative ℤ))]
namespace PositivityTheory.Sph.M2.ZC
theorem _root_.solution {y : L} : y ∈ intL L ↔ Valued.v y ≤ (1 : WithZero (Multiplicative ℤ)) := Iff.rfl
end PositivityTheory.Sph.M2.ZC
