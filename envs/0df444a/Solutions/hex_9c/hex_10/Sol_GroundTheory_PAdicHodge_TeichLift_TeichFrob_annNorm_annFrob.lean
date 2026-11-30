-- Prove2me | solution 1 for GroundTheory.PAdicHodge.TeichLift.TeichFrob.annNorm_annFrob
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-30T16:46:33.059967+00:00
-- url     : https://prove2.me/submissions/b7dcdf11-ceca-4311-ae0d-c081e6163e32

import Mathlib
import Definitions.hex_ac.hex_9c.Def_GroundTheory_PAdicHodge_ExtRobbaEigenGlue
import Definitions.hex_27.hex_9d.Def_GroundTheory_PAdicHodge_ExtRobbaIsoLift
import Definitions.hex_77.hex_18.Def_GroundTheory_PAdicHodge_WAFracAnn
import Theorems.hex_91.hex_be.Thm_GroundTheory_PAdicHodge_TeichLift_annNorm_coe
import Theorems.hex_0d.hex_3e.Thm_GroundTheory_PAdicHodge_TeichLift_continuous_annNorm
import Theorems.hex_ec.hex_c7.Thm_GroundTheory_PAdicHodge_TeichLift_TeichFrob_annFrob_coe
import Theorems.hex_70.hex_f4.Thm_GroundTheory_PAdicHodge_TeichLift_TeichFrob_continuous_annFrob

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
open GroundTheory.PAdicHodge.TeichLift.TeichFrob
variable {T} (F : T.TeichFrob)
namespace GroundTheory.PAdicHodge.TeichLift.TeichFrob
theorem _root_.solution (r : AnnRad ρ0 σ0) (x : T.Ann ρ0 σ0) :
    T.annNorm _ _ (F.annPowRad r) (F.annFrob x) = T.annNorm ρ0 σ0 r x ^ p ^ F.a :=
  Completion.induction_on x
    (isClosed_eq ((T.continuous_annNorm _).comp F.continuous_annFrob) ((T.continuous_annNorm r).pow _))
    fun b => by rw [annFrob_coe, annNorm_coe, annNorm_coe, F.gaussNorm_coreFrob]
end GroundTheory.PAdicHodge.TeichLift.TeichFrob
