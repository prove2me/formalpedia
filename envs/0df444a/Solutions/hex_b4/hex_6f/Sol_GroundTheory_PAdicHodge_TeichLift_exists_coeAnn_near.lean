-- Prove2me | solution 1 for GroundTheory.PAdicHodge.TeichLift.exists_coeAnn_near
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-30T16:50:50.07262+00:00
-- url     : https://prove2.me/submissions/a26dacb5-4036-4b22-993c-6d371d9bc373

import Mathlib
import Definitions.hex_ac.hex_9c.Def_GroundTheory_PAdicHodge_ExtRobbaEigenGlue
import Definitions.hex_27.hex_9d.Def_GroundTheory_PAdicHodge_ExtRobbaIsoLift
import Definitions.hex_77.hex_18.Def_GroundTheory_PAdicHodge_WAFracAnn
import Theorems.hex_14.hex_5e.Thm_GroundTheory_PAdicHodge_TeichLift_annNorm_sub_le_dist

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
open Laurent Filter Topology UniformSpace Uniformity
variable {p : ℕ} [hp : Fact p.Prime] {L : Type*} [NontriviallyNormedField L] [IsUltrametricDist L]
  [CharP L p] [PerfectRing L p] {Γ : Type*} [CommRing Γ] (T : TeichLift p L Γ)
  (ρ0 : Set.Ioo (0 : ℝ) 1) (σ0 : Set.Ioc (0 : ℝ) ρ0)
variable {ρ0 σ0}
namespace GroundTheory.PAdicHodge.TeichLift
theorem _root_.solution (x : T.Ann ρ0 σ0) {ε : ℝ} (hε : 0 < ε) :
    ∃ b : T.Econ ρ0, ∀ r : AnnRad ρ0 σ0, T.annNorm ρ0 σ0 r (x - T.coeAnn b) < ε := by
  obtain ⟨b, hb⟩ := Completion.denseRange_coe.exists_dist_lt x hε
  exact ⟨b, fun r => (T.annNorm_sub_le_dist r _ _).trans_lt hb⟩
end GroundTheory.PAdicHodge.TeichLift
