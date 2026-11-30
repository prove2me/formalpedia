-- Prove2me | solution 1 for GroundTheory.PAdicHodge.TeichLift.TeichIso.annMap_coeAnn
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-30T16:40:02.274261+00:00
-- url     : https://prove2.me/submissions/b0192320-84fd-4728-9274-068ea260efac

import Mathlib
import Definitions.hex_ac.hex_9c.Def_GroundTheory_PAdicHodge_ExtRobbaEigenGlue
import Definitions.hex_27.hex_9d.Def_GroundTheory_PAdicHodge_ExtRobbaIsoLift
import Definitions.hex_77.hex_18.Def_GroundTheory_PAdicHodge_WAFracAnn
import Theorems.hex_fa.hex_3f.Thm_GroundTheory_PAdicHodge_TeichLift_TeichIso_annMap_coe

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
open GroundTheory.PAdicHodge.TeichLift.TeichIso
variable {T} (G : T.TeichIso)
namespace GroundTheory.PAdicHodge.TeichLift.TeichIso
theorem _root_.solution (b : T.Econ ρ0) : G.annMap (T.coeAnn (σ0 := σ0) b) = T.coeAnn (G.econMap ρ0 b) :=
  G.annMap_coe _
end GroundTheory.PAdicHodge.TeichLift.TeichIso
