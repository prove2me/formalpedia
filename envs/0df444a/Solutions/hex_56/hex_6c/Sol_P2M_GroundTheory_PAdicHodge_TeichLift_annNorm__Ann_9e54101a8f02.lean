-- Prove2me | solution 1 for P2M_GroundTheory_PAdicHodge_TeichLift_annNorm__Ann_9e54101a8f02
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T06:51:27.767456+00:00
-- url     : https://prove2.me/submissions/a4168f4f-e630-4f31-90b6-667da4440436

import Mathlib
import Definitions.hex_77.hex_18.Def_GroundTheory_PAdicHodge_WAFracAnn
import Definitions.hex_62.hex_bd.Def_GroundTheory_PAdicHodge_ToUntiltFieldEqZeroIff
import Definitions.hex_0e.hex_c2.Def_GroundTheory_PAdicHodge_ExtRobbaRoot
import Definitions.hex_7d.hex_16.Def_GroundTheory_PAdicHodge_WAFracAnnPt
import Theorems.hex_50.hex_4b.Thm_P2M_GroundTheory_PAdicHodge_TeichLift__Ann_eq_toAnn_13d114b44d68
import Theorems.hex_23.hex_a5.Thm_GroundTheory_PAdicHodge_TeichLift_annNorm_toAnn
import Theorems.hex_00.hex_66.Thm_P2M_GroundTheory_PAdicHodge_TeichLift_extNorm__Ext_453bf0b07e8f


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
theorem _root_.solution (r : AnnRad ρ0 σ0) :
    T.annNorm ρ0 σ0 r (T.ξAnn ξ) = max (T.ptRad ξ) r := by
  rw [ξAnn_eq_toAnn, annNorm_toAnn, T.extNorm_ξExt hξ]; rfl
end GroundTheory.PAdicHodge.TeichLift
