-- Prove2me | solution 1 for P2M_GroundTheory_PAdicHodge_TeichLift_TeichFrob___mem_span_pow_01d6ca745a11
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T12:48:53.749504+00:00
-- url     : https://prove2.me/submissions/3ef88913-a3ae-425f-9d52-ec9d72963875

import Mathlib
import Definitions.hex_5f.hex_9b.Def_GroundTheory_PAdicHodge_ExtRobbaFrob
import Definitions.hex_ff.hex_13.Def_GroundTheory_PAdicHodge_ExtRobbaDMRankOne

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
set_option linter.unusedSectionVars false
open GroundTheory GroundTheory.PAdicHodge
open Polynomial Laurent Filter Topology
open GroundTheory.PAdicHodge.TeichLift
variable {p : ℕ} [hp : Fact p.Prime] {L : Type*} [NontriviallyNormedField L] [IsUltrametricDist L]
  [CharP L p] [PerfectRing L p] {Γ : Type*} [CommRing Γ] (T : TeichLift p L Γ)
open GroundTheory.PAdicHodge.TeichLift.TeichFrob
variable {T} (F : T.TeichFrob)
namespace GroundTheory.PAdicHodge.TeichLift.TeichFrob
theorem _root_.solution {x : Γ} {n : ℕ} (hx : x ∈ Ideal.span {T.π ^ n}) :
    F.φ x ∈ Ideal.span {T.π ^ n} := by
  obtain ⟨y, rfl⟩ := T.mem_span_pow.1 hx
  rw [map_mul, map_pow, F.φ_π, mul_pow, mul_assoc]
  exact T.π_pow_mul_mem le_rfl _
end GroundTheory.PAdicHodge.TeichLift.TeichFrob
