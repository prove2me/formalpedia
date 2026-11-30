-- Prove2me | solution 1 for GlobalTheory.SubZeta.infinite_of_dvr
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T13:10:53.090906+00:00
-- url     : https://prove2.me/submissions/dd752cff-7d0d-404f-9cfb-9bf35284f482

import Mathlib
import Definitions.hex_8d.hex_02.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SumSublatticeIndexRpowLeSolomon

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
open GlobalTheory GlobalTheory.SubZeta
variable {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
namespace GlobalTheory.SubZeta
theorem _root_.solution : Infinite O := by
  by_contra h
  rw [not_infinite_iff_finite] at h
  exact IsDiscreteValuationRing.not_isField O (Finite.isField_of_domain O)
end GlobalTheory.SubZeta
