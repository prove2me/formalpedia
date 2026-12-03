-- Prove2me | solution 1 for P2M_GroundTheory_PAdicHodge_TeichLift__Ann_eq_toAnn_13d114b44d68
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T06:49:05.076559+00:00
-- url     : https://prove2.me/submissions/f1a27987-c76b-4f61-a606-a7fcc973ea3a

import Mathlib
import Definitions.hex_77.hex_18.Def_GroundTheory_PAdicHodge_WAFracAnn
import Definitions.hex_62.hex_bd.Def_GroundTheory_PAdicHodge_ToUntiltFieldEqZeroIff
import Definitions.hex_0e.hex_c2.Def_GroundTheory_PAdicHodge_ExtRobbaRoot
import Definitions.hex_7d.hex_16.Def_GroundTheory_PAdicHodge_WAFracAnnPt
import Theorems.hex_6f.hex_32.Thm_GroundTheory_PAdicHodge_TeichLift_toAnn_coe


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
namespace GroundTheory.PAdicHodge.TeichLift
theorem _root_.solution (ξ : T.int) : T.ξAnn (ρ0 := ρ0) (σ0 := σ0) ξ = T.toAnn ρ0 σ0 (T.ξExt ξ ρ0) := by
  rw [ξExt, toAnn_coe]; rfl
end GroundTheory.PAdicHodge.TeichLift
