-- Prove2me | solution 1 for GroundTheory.PAdicHodge.FrobeniusLift.eventually_gaussNorm_phi
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T20:07:20.661216+00:00
-- url     : https://prove2.me/submissions/53428b38-a360-4f5b-9931-26ed9cc028eb

import Mathlib
import Definitions.hex_ce.hex_57.Def_GroundTheory_PAdicHodge_RobbaAmice
import Definitions.hex_0e.hex_1d.Def_GroundTheory_PAdicHodge_SlopeFrobenius
import Theorems.hex_68.hex_3c.Thm_GroundTheory_PAdicHodge_FrobeniusLift_gaussNorm_phiSeq
import Theorems.hex_ea.hex_14.Thm_GroundTheory_PAdicHodge_FrobeniusLift_eventually_phi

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
open Filter Topology Laurent
set_option linter.unusedSectionVars false
variable {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
open GroundTheory.PAdicHodge.FrobeniusLift
variable {F : FrobeniusLift K}
variable {ρ : ℝ}
namespace GroundTheory.PAdicHodge.FrobeniusLift
theorem _root_.solution (f : Robba K) :
    ∀ᶠ ρ in 𝓝[<] (1 : ℝ), gaussNorm (F.phi f).coeff ρ = gaussNorm f.coeff (ρ ^ F.q) :=
  (eventually_phi f).mono fun _ h => gaussNorm_phiSeq h.1 h.2.1 h.2.2.1
end GroundTheory.PAdicHodge.FrobeniusLift
