-- Prove2me | solution 1 for GlobalTheory.LatticePairSum.det_map_ne_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T13:08:36.066454+00:00
-- url     : https://prove2.me/submissions/52e29cb8-71b9-4350-95e3-6f2b62642627

import Mathlib
import Definitions.hex_e5.hex_47.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_LengthCommensurableSpanSpanOfDetNeZero
import Definitions.hex_da.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsLengthEqAndCardEqPowOfIsFiniteLength
import Definitions.hex_cc.hex_33.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SumSublatticeIndexRpowLeSolomonStatement
import Definitions.hex_b3.hex_20.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SumLatticePairsIndexRpowLe

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Filter Topology
open scoped InnerProductSpace BigOperators
open GlobalTheory GlobalTheory.LatticePairSum
variable {O K : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
  [Field K] [Algebra O K] [IsFractionRing O K] {r : ℕ}
omit [IsDiscreteValuationRing O]
namespace GlobalTheory.LatticePairSum
theorem _root_.solution (B : Matrix (Fin r) (Fin r) O) (hB : B.det ≠ 0) :
    (B.map (algebraMap O K)).det ≠ 0 := by
  have h1 : (B.map (algebraMap O K)).det = algebraMap O K B.det :=
    (RingHom.map_det (algebraMap O K) B).symm
  rw [h1]
  exact fun h => hB (IsFractionRing.injective O K (by simpa using h))
end GlobalTheory.LatticePairSum
