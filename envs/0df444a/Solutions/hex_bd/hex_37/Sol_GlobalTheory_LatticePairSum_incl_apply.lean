-- Prove2me | solution 1 for GlobalTheory.LatticePairSum.incl_apply
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T13:06:56.158516+00:00
-- url     : https://prove2.me/submissions/4b608f92-accb-4820-beab-95f0e71f986a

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
variable (O K : Type) [CommRing O] [IsDomain O] [Field K] [Algebra O K] [IsFractionRing O K]
  {r : ℕ}
variable {O K}
namespace GlobalTheory.LatticePairSum
theorem _root_.solution (x : Fin r → O) (i : Fin r) : incl O K r x i = algebraMap O K (x i) := rfl
end GlobalTheory.LatticePairSum
