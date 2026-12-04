-- Prove2me | solution 1 for GroundTheory.PAdicHodge.FrobeniusLift.gaussNorm_phi
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T22:13:29.471266+00:00
-- url     : https://prove2.me/submissions/f48337b7-1cc4-4790-8768-8051fdc2ea17

import Mathlib
import Definitions.hex_ce.hex_57.Def_GroundTheory_PAdicHodge_RobbaAmice
import Definitions.hex_0e.hex_1d.Def_GroundTheory_PAdicHodge_SlopeFrobenius
import Theorems.hex_b4.hex_0b.Thm_GroundTheory_PAdicHodge_FrobeniusLift_eventually_gaussNorm_phi
import Theorems.hex_2d.hex_74.Thm_GroundTheory_PAdicHodge_Robba_tendsto_gaussNorm_norm1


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
theorem _root_.solution {f : Robba K} (hf : f ∈ Robba.bounded K) :
    Robba.norm1 (F.phi f) = Robba.norm1 f := by
  have h1 := Robba.tendsto_gaussNorm_norm1 (phi_mem_bounded (F := F) hf)
  have h2 := (Robba.tendsto_gaussNorm_norm1 hf).comp (tendsto_pow_q (F := F))
  exact tendsto_nhds_unique h1 (h2.congr' ((eventually_gaussNorm_phi f).mono fun _ h => h.symm))
end GroundTheory.PAdicHodge.FrobeniusLift
