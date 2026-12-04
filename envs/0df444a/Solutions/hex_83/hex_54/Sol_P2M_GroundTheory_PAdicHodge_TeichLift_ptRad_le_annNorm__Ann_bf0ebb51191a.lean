-- Prove2me | solution 1 for P2M_GroundTheory_PAdicHodge_TeichLift_ptRad_le_annNorm__Ann_bf0ebb51191a
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T11:43:16.681015+00:00
-- url     : https://prove2.me/submissions/378f9b5e-32c9-4362-9541-fecbaaac14e6

import Mathlib
import Definitions.hex_77.hex_18.Def_GroundTheory_PAdicHodge_WAFracAnn
import Definitions.hex_62.hex_bd.Def_GroundTheory_PAdicHodge_ToUntiltFieldEqZeroIff
import Definitions.hex_0e.hex_c2.Def_GroundTheory_PAdicHodge_ExtRobbaRoot
import Definitions.hex_7d.hex_16.Def_GroundTheory_PAdicHodge_WAFracAnnPt
import Theorems.hex_56.hex_6c.Thm_P2M_GroundTheory_PAdicHodge_TeichLift_annNorm__Ann_9e54101a8f02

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
  {ρ0 : Set.Ioo (0 : ℝ) 1} {σ0 : Set.Ioc (0 : ℝ) ρ0}
variable {ξ : T.int} (hξ : T.IsPrimOne ξ)
include hξ
namespace GroundTheory.PAdicHodge.TeichLift
theorem _root_.solution (r : AnnRad ρ0 σ0) : T.ptRad ξ ≤ T.annNorm ρ0 σ0 r (T.ξAnn ξ) := by
  rw [T.annNorm_ξAnn hξ]; exact le_max_left _ _
end GroundTheory.PAdicHodge.TeichLift
