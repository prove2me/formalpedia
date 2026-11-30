-- Prove2me | solution 1 for GroundTheory.PAdicHodge.TeichLift.mult_sum_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T08:36:46.970945+00:00
-- url     : https://prove2.me/submissions/2a1fff78-f4f9-40c6-9822-63bfe8907a2f

import Mathlib
import Definitions.hex_f6.hex_91.Def_GroundTheory_PAdicHodge_IsUnitOfRadOfMultEqZero
import Definitions.hex_72.hex_a3.Def_GroundTheory_PAdicHodge_CauchySeqOfIncrements
import Theorems.hex_97.hex_26.Thm_GroundTheory_PAdicHodge_TeichLift_mult_nonneg
import Theorems.hex_f3.hex_c6.Thm_GroundTheory_PAdicHodge_TeichLift_sum_mult_breaksR


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.PAdicHodge
open GroundTheory.PAdicHodge.TeichLift
open Laurent Filter Topology UniformSpace
variable {p : ℕ} [hp : Fact p.Prime] {L : Type*} [NontriviallyNormedField L] [IsUltrametricDist L]
  [CharP L p] [PerfectRing L p] {Γ : Type*} [CommRing Γ] (T : TeichLift p L Γ)
variable {ρ0 : Set.Ioo (0 : ℝ) 1}
namespace GroundTheory.PAdicHodge.TeichLift
theorem _root_.solution {x : T.RobbaExt ρ0} (hx : x ≠ 0) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (hb : b < ρ0) : 0 ≤ T.highIdx x b - T.lowIdx x a := by
  rw [← T.sum_mult_breaksR hx ha hab hb]
  exact Finset.sum_nonneg fun σ _ => T.mult_nonneg x σ
end GroundTheory.PAdicHodge.TeichLift
