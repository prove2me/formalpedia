-- Prove2me | solution 1 for GlobalTheory.CoeffComplete.norm_natCast_prime_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T13:00:36.661124+00:00
-- url     : https://prove2.me/submissions/47cdf040-b6a7-4f07-a684-c559feb05a05

import Mathlib
import Definitions.hex_39.hex_4b.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ExistsAlgebraMapEqRoot
import Definitions.hex_d9.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CompleteSpaceOfFinitePadicIntUnitBall

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PowerSeries GlobalTheory.BK
open GlobalTheory GlobalTheory.CoeffComplete
open Filter Topology
variable {l : ℕ} [Fact l.Prime] {O K : Type} [CommRing O] [Algebra ℤ_[l] O]
  [NormedField K] [Algebra O K] [IsUnitBall O K] [NormedAlgebra ℚ_[l] K]
namespace GlobalTheory.CoeffComplete
theorem _root_.solution : ‖(l : K)‖ = (l : ℝ)⁻¹ := by
  rw [← map_natCast (algebraMap ℚ_[l] K) l, norm_algebraMap']
  exact Padic.norm_p
end GlobalTheory.CoeffComplete
