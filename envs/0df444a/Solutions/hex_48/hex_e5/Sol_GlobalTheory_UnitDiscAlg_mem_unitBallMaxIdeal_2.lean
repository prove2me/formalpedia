-- Prove2me | solution 2 for GlobalTheory.UnitDiscAlg.mem_unitBallMaxIdeal
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T05:58:03.643306+00:00
-- url     : https://prove2.me/submissions/ca7807d5-fbed-418d-ad15-e42e058a4bc4

import Mathlib
import Definitions.hex_e8.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_UltrametricNormDetOneAddSmul
import Definitions.hex_47.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_ClosedBallValuationSubringToSubring
import Definitions.hex_2f.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CommutingIntegralMatrixTopnil
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Polynomial
open GlobalTheory GlobalTheory.UnitDiscAlg
variable (E : Type) [NontriviallyNormedField E] [IsUltrametricDist E]
theorem solution {t : unitBallSubring E} :
    t ∈ unitBallMaxIdeal E ↔ ‖(t : E)‖ < 1 := by 
  exact Iff.rfl
