-- Prove2me | solution 1 for GroundTheory.PAdicHodge.TeichLift.annNorm_add_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-30T16:46:27.005354+00:00
-- url     : https://prove2.me/submissions/794ad78f-de7f-4cdd-ba20-063d2474e1d1

import Mathlib
import Definitions.hex_ac.hex_9c.Def_GroundTheory_PAdicHodge_ExtRobbaEigenGlue
import Definitions.hex_27.hex_9d.Def_GroundTheory_PAdicHodge_ExtRobbaIsoLift
import Definitions.hex_77.hex_18.Def_GroundTheory_PAdicHodge_WAFracAnn
import Theorems.hex_53.hex_a0.Thm_GroundTheory_PAdicHodge_TeichLift_coreVal_add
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
open Laurent Filter Topology UniformSpace Uniformity
variable {p : ℕ} [hp : Fact p.Prime] {L : Type*} [NontriviallyNormedField L] [IsUltrametricDist L]
  [CharP L p] [PerfectRing L p] {Γ : Type*} [CommRing Γ] (T : TeichLift p L Γ)
  (ρ0 : Set.Ioo (0 : ℝ) 1) (σ0 : Set.Ioc (0 : ℝ) ρ0)
variable {ρ0 σ0}
namespace GroundTheory.PAdicHodge.TeichLift
theorem _root_.solution (r : AnnRad ρ0 σ0) (x y : T.Ann ρ0 σ0) :
    T.annNorm ρ0 σ0 r (x + y) ≤ max (T.annNorm ρ0 σ0 r x) (T.annNorm ρ0 σ0 r y) :=
  Completion.induction_on₂ x y
    (isClosed_le ((T.continuous_annNorm r).comp continuous_add)
      (((T.continuous_annNorm r).comp continuous_fst).max ((T.continuous_annNorm r).comp continuous_snd)))
    fun a b => by
      rw [← Completion.coe_add, annNorm_coe, annNorm_coe, annNorm_coe, coreVal_add]
      have hr0 : (0 : ℝ) < r := σ0.2.1.trans_le r.2.1
      have hr1 : (r : ℝ) < 1 := r.2.2.trans_lt ρ0.2.2
      exact (T.convergesAt_coeffB_add hr0 hr1 (T.convergesAt_coreVal a r) (T.convergesAt_coreVal b r)).2
end GroundTheory.PAdicHodge.TeichLift
