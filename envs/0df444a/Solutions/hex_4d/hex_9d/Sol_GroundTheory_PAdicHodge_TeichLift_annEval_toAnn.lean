-- Prove2me | solution 1 for GroundTheory.PAdicHodge.TeichLift.annEval_toAnn
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T07:56:49.213001+00:00
-- url     : https://prove2.me/submissions/561cefdb-8a2c-4c64-9328-f9066e860d5c

import Mathlib
import Definitions.hex_77.hex_18.Def_GroundTheory_PAdicHodge_WAFracAnn
import Definitions.hex_62.hex_bd.Def_GroundTheory_PAdicHodge_ToUntiltFieldEqZeroIff
import Definitions.hex_0e.hex_c2.Def_GroundTheory_PAdicHodge_ExtRobbaRoot
import Definitions.hex_7d.hex_16.Def_GroundTheory_PAdicHodge_WAFracAnnPt
import Theorems.hex_bc.hex_ae.Thm_GroundTheory_PAdicHodge_TeichLift_annEval_coeAnn
import Theorems.hex_ce.hex_b0.Thm_GroundTheory_PAdicHodge_TeichLift_continuous_annEval
import Theorems.hex_28.hex_97.Thm_GroundTheory_PAdicHodge_TeichLift_continuous_ptEval
import Theorems.hex_40.hex_c9.Thm_GroundTheory_PAdicHodge_TeichLift_continuous_toAnn
import Theorems.hex_17.hex_ad.Thm_GroundTheory_PAdicHodge_TeichLift_ptEval_coe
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
variable {ξ : T.int} (hξ : T.IsPrimOne ξ)
variable (hr : T.ptRad ξ ∈ Set.Icc (σ0 : ℝ) ρ0)
namespace GroundTheory.PAdicHodge.TeichLift
theorem _root_.solution (w : T.RobbaExt ρ0) : T.annEval hξ hr (T.toAnn ρ0 σ0 w) = T.ptEval hξ hr.2 w :=
  Completion.induction_on w
    (isClosed_eq ((T.continuous_annEval hξ hr).comp T.continuous_toAnn) (T.continuous_ptEval hξ hr.2))
    fun b => by rw [toAnn_coe, annEval_coeAnn, ptEval_coe]
end GroundTheory.PAdicHodge.TeichLift
