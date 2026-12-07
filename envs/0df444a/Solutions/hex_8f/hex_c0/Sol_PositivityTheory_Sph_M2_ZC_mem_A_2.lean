-- Prove2me | solution 2 for PositivityTheory.Sph.M2.ZC.mem_A
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T06:00:47.56724+00:00
-- url     : https://prove2.me/submissions/63a9bda4-abaa-43d0-9b94-ac223f59e635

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
theorem solution {r y : L} : y ∈ A r ↔ r * y ∈ intL L := by 
  exact Iff.rfl
