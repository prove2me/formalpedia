-- Prove2me | solution 1 for GroundTheory.PAdicHodge.TeichLift.annNorm_annRes
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-30T16:46:37.036627+00:00
-- url     : https://prove2.me/submissions/f999bab6-b9a7-46bf-9fc6-703f279d65f1

import Mathlib
import Definitions.hex_ac.hex_9c.Def_GroundTheory_PAdicHodge_ExtRobbaEigenGlue
import Definitions.hex_27.hex_9d.Def_GroundTheory_PAdicHodge_ExtRobbaIsoLift
import Definitions.hex_77.hex_18.Def_GroundTheory_PAdicHodge_WAFracAnn
import Theorems.hex_91.hex_be.Thm_GroundTheory_PAdicHodge_TeichLift_annNorm_coe
import Theorems.hex_0d.hex_3e.Thm_GroundTheory_PAdicHodge_TeichLift_continuous_annNorm
import Theorems.hex_c0.hex_f5.Thm_GroundTheory_PAdicHodge_TeichLift_annRes_coe
import Theorems.hex_5e.hex_86.Thm_GroundTheory_PAdicHodge_TeichLift_continuous_annRes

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
variable {ρ1 : Set.Ioo (0 : ℝ) 1} (σ1 : Set.Ioc (0 : ℝ) ρ1) (h : (ρ1 : ℝ) ≤ ρ0)
variable {σ1} (hσ : (σ0 : ℝ) ≤ σ1)
namespace GroundTheory.PAdicHodge.TeichLift
theorem _root_.solution (r : AnnRad ρ1 σ1) (x : T.Ann ρ0 σ0) :
    T.annNorm ρ1 σ1 r (T.annRes h hσ x) = T.annNorm ρ0 σ0 (annRadOf h hσ r) x :=
  Completion.induction_on x
    (isClosed_eq ((T.continuous_annNorm r).comp (T.continuous_annRes h hσ)) (T.continuous_annNorm _))
    fun b => by rw [annRes_coe, annNorm_coe, annNorm_coe, coreVal_coreIncl]; rfl
end GroundTheory.PAdicHodge.TeichLift
