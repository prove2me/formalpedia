-- Prove2me | solution 1 for GroundTheory.PAdicHodge.TeichLift.norm_annEval_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T06:50:26.836146+00:00
-- url     : https://prove2.me/submissions/b6290ffc-24ca-48f1-8096-7dbc6b1539fa

import Mathlib
import Definitions.hex_77.hex_18.Def_GroundTheory_PAdicHodge_WAFracAnn
import Definitions.hex_62.hex_bd.Def_GroundTheory_PAdicHodge_ToUntiltFieldEqZeroIff
import Definitions.hex_0e.hex_c2.Def_GroundTheory_PAdicHodge_ExtRobbaRoot
import Definitions.hex_7d.hex_16.Def_GroundTheory_PAdicHodge_WAFracAnnPt
import Theorems.hex_4a.hex_44.Thm_GroundTheory_PAdicHodge_TeichLift_annEval_coe
import Theorems.hex_ce.hex_b0.Thm_GroundTheory_PAdicHodge_TeichLift_continuous_annEval
import Theorems.hex_91.hex_be.Thm_GroundTheory_PAdicHodge_TeichLift_annNorm_coe
import Theorems.hex_0d.hex_3e.Thm_GroundTheory_PAdicHodge_TeichLift_continuous_annNorm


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
variable (hr : T.ptRad ξ ∈ Set.Icc (σ0 : ℝ) ρ0)
namespace GroundTheory.PAdicHodge.TeichLift
theorem _root_.solution (x : T.Ann ρ0 σ0) :
    ‖T.annEval hξ hr x‖ ≤ T.annNorm ρ0 σ0 (T.ptAnnRad hr) x :=
  Completion.induction_on x
    (isClosed_le ((T.continuous_annEval hξ hr).norm) (T.continuous_annNorm _))
    fun b => by rw [annEval_coe, annNorm_coe]; exact T.norm_coreEval_le hξ hr b
end GroundTheory.PAdicHodge.TeichLift
