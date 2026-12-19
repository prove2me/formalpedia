-- Prove2me | solution 1 for GroundTheory.PAdicHodge.TeichLift.annNormR_of_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-19T00:07:13.834367+00:00
-- url     : https://prove2.me/submissions/bd1cfa3e-7994-4740-a774-6119d6e86953

import Mathlib
import Definitions.hex_77.hex_18.Def_GroundTheory_PAdicHodge_WAFracAnn
import Definitions.hex_ac.hex_4f.Def_GroundTheory_PAdicHodge_WAPeriodT
import Definitions.hex_09.hex_92.Def_GroundTheory_PAdicHodge_BCrisNewtonApprox
import Definitions.hex_eb.hex_95.Def_GroundTheory_PAdicHodge_ACrisGalois
import Definitions.hex_7f.hex_ab.Def_GroundTheory_PAdicHodge_WAFracAnnCris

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
set_option linter.unusedSectionVars false
open GroundTheory GroundTheory.PAdicHodge
open Laurent Filter Topology UniformSpace
open GroundTheory.PAdicHodge.TeichLift
variable {p : ℕ} [hp : Fact p.Prime] {L : Type*} [NontriviallyNormedField L] [IsUltrametricDist L]
  [CharP L p] [PerfectRing L p] {Γ : Type*} [CommRing Γ] (T : TeichLift p L Γ)
  {ρ0 : Set.Ioo (0 : ℝ) 1} {σ0 : Set.Ioc (0 : ℝ) ρ0}
namespace GroundTheory.PAdicHodge.TeichLift
theorem _root_.solution (x : T.Ann ρ0 σ0) (r : AnnRad ρ0 σ0) :
    T.annNormR x r = T.annNorm ρ0 σ0 r x := by
  rw [annNormR, dif_pos r.2]
end GroundTheory.PAdicHodge.TeichLift
