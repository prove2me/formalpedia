-- Prove2me | solution 1 for GroundTheory.PAdicHodge.TeichLift.upperPart_eq_algebraMap
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T07:50:03.257509+00:00
-- url     : https://prove2.me/submissions/2d7de22e-dd58-419a-8427-2d308bd6a8bf

import Mathlib
import Definitions.hex_ac.hex_9c.Def_GroundTheory_PAdicHodge_ExtRobbaEigenGlue
import Definitions.hex_4c.hex_ee.Def_GroundTheory_PAdicHodge_ExtRobbaLimit
import Definitions.hex_98.hex_fc.Def_GroundTheory_PAdicHodge_SlopeDescentBounded
import Theorems.hex_7d.hex_ac.Thm_GroundTheory_PAdicHodge_TeichLift_sub_partialSum_mem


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
open Laurent Filter Topology UniformSpace
open GroundTheory.PAdicHodge.TeichLift
variable {p : ℕ} [hp : Fact p.Prime] {L : Type*} [NontriviallyNormedField L] [IsUltrametricDist L]
  [CharP L p] [PerfectRing L p] {Γ : Type*} [CommRing Γ] (T : TeichLift p L Γ)
namespace GroundTheory.PAdicHodge.TeichLift
theorem _root_.solution (b : T.B) : ∃ w : Γ, T.upperPart b = algebraMap Γ T.B w := by
  obtain ⟨w, hw⟩ := T.mem_span_pow.1 (T.sub_partialSum_mem (T.num b) (T.den b))
  refine ⟨w, ?_⟩
  rw [upperPart, hw, map_mul, map_pow]
  calc algebraMap Γ T.B T.π ^ T.den b * algebraMap Γ T.B w * IsLocalization.Away.invSelf T.π ^ T.den b
      = algebraMap Γ T.B w * (algebraMap Γ T.B T.π * IsLocalization.Away.invSelf T.π) ^ T.den b := by
        ring
    _ = algebraMap Γ T.B w := by rw [IsLocalization.Away.mul_invSelf, one_pow, mul_one]
end GroundTheory.PAdicHodge.TeichLift
