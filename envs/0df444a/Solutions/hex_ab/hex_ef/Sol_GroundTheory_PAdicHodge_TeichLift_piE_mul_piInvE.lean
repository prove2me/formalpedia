-- Prove2me | solution 1 for GroundTheory.PAdicHodge.TeichLift.piE_mul_piInvE
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T19:41:27.124129+00:00
-- url     : https://prove2.me/submissions/4d1d8f8a-737d-475a-a9ab-da94c41f59bb

import Mathlib
import Definitions.hex_ac.hex_9c.Def_GroundTheory_PAdicHodge_ExtRobbaEigenGlue
import Definitions.hex_c0.hex_3d.Def_GroundTheory_PAdicHodge_ExtRobbaEigenStep
import Theorems.hex_c3.hex_9e.Thm_GroundTheory_PAdicHodge_TeichLift_ofAll_mul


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
  [CharP L p] [PerfectRing L p] {Γ : Type*} [CommRing Γ] {T : TeichLift p L Γ}
namespace GroundTheory.PAdicHodge.TeichLift
theorem _root_.solution (σ : Set.Ioo (0 : ℝ) 1) : T.piE σ * T.piInvE σ = 1 := by
  have : algebraMap Γ T.B T.π * IsLocalization.Away.invSelf T.π = 1 :=
    IsLocalization.Away.mul_invSelf T.π
  have h1 : T.ofAll _ (convAll_π.mul convAll_invSelf) σ = ((1 : T.Econ σ) : T.RobbaExt σ) := by
    rw [ofAll]; congr 1; exact Subtype.ext this
  rw [piE, piInvE, ← ofAll_mul, h1, Completion.coe_one]
end GroundTheory.PAdicHodge.TeichLift
