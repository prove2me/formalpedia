-- Prove2me | solution 1 for GroundTheory.PAdicHodge.TeichLift.annNorm_coe
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-30T16:44:28.260668+00:00
-- url     : https://prove2.me/submissions/2a6d1e2c-bc1e-4c9e-acd1-914f942fc548

import Mathlib
import Definitions.hex_ac.hex_9c.Def_GroundTheory_PAdicHodge_ExtRobbaEigenGlue
import Definitions.hex_27.hex_9d.Def_GroundTheory_PAdicHodge_ExtRobbaIsoLift
import Definitions.hex_77.hex_18.Def_GroundTheory_PAdicHodge_WAFracAnn
import Theorems.hex_e0.hex_21.Thm_GroundTheory_PAdicHodge_TeichLift_uniformContinuous_gaussNorm_ann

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
theorem _root_.solution (r : AnnRad ρ0 σ0) (b : T.AnnCore ρ0 σ0) :
    T.annNorm ρ0 σ0 r (b : T.Ann ρ0 σ0) = gaussNorm (T.coeffB (T.coreVal ρ0 σ0 b)) r :=
  Completion.extension_coe (T.uniformContinuous_gaussNorm_ann r) b
end GroundTheory.PAdicHodge.TeichLift
