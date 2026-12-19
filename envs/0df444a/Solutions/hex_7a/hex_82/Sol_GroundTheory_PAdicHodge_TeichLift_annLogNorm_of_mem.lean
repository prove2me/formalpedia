-- Prove2me | solution 1 for GroundTheory.PAdicHodge.TeichLift.annLogNorm_of_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-19T00:08:37.69018+00:00
-- url     : https://prove2.me/submissions/8f2eed22-cd8c-448f-8ce7-8a794a40042d

import Mathlib
import Definitions.hex_7f.hex_ab.Def_GroundTheory_PAdicHodge_WAFracAnnCris
import Definitions.hex_7d.hex_16.Def_GroundTheory_PAdicHodge_WAFracAnnPt
import Definitions.hex_a9.hex_d7.Def_GroundTheory_PAdicHodge_IsUnitAnnResOfMultEqZero
import Theorems.hex_66.hex_aa.Thm_GroundTheory_PAdicHodge_TeichLift_annNormR_of_mem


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
open GroundTheory.PAdicHodge.TeichLift
open Laurent Filter Topology UniformSpace
variable {p : ℕ} [hp : Fact p.Prime] {L : Type*} [NontriviallyNormedField L] [IsUltrametricDist L]
  [CharP L p] [PerfectRing L p] {Γ : Type*} [CommRing Γ] (T : TeichLift p L Γ)
  {ρ0 : Set.Ioo (0 : ℝ) 1} {σ0 : Set.Ioc (0 : ℝ) ρ0}
namespace GroundTheory.PAdicHodge.TeichLift
theorem _root_.solution (q : T.Ann ρ0 σ0) (r : AnnRad ρ0 σ0) :
    T.annLogNorm q (Real.log r) = Real.log (T.annNorm ρ0 σ0 r q) := by
  rw [annLogNorm, Real.exp_log (σ0.2.1.trans_le r.2.1), T.annNormR_of_mem q r]
end GroundTheory.PAdicHodge.TeichLift
