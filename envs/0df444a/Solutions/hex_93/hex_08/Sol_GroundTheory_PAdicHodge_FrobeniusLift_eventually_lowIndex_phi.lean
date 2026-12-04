-- Prove2me | solution 1 for GroundTheory.PAdicHodge.FrobeniusLift.eventually_lowIndex_phi
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T22:17:32.975417+00:00
-- url     : https://prove2.me/submissions/5e83d7fd-e0bc-4def-8475-a76e53248987

import Mathlib
import Definitions.hex_ce.hex_57.Def_GroundTheory_PAdicHodge_RobbaAmice
import Definitions.hex_0e.hex_1d.Def_GroundTheory_PAdicHodge_SlopeFrobenius
import Theorems.hex_41.hex_96.Thm_GroundTheory_PAdicHodge_FrobeniusLift_lowIndex_phiSeq
import Theorems.hex_2d.hex_3f.Thm_GroundTheory_PAdicHodge_FrobeniusLift_highIndex_phiSeq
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
theorem _root_.solution {f : Robba K} (hf : f ≠ 0) :
    ∀ᶠ ρ in 𝓝[<] (1 : ℝ), lowIndex (F.phi f).coeff ρ = (F.q : ℤ) * lowIndex f.coeff (ρ ^ F.q) ∧
      highIndex (F.phi f).coeff ρ = (F.q : ℤ) * highIndex f.coeff (ρ ^ F.q) := by
  have hf0 : f.coeff ≠ 0 := fun h => hf (Robba.ext h)
  exact (eventually_phi f).mono fun _ h =>
    ⟨lowIndex_phiSeq h.1 h.2.1 h.2.2.1 h.2.2.2 hf0, highIndex_phiSeq h.1 h.2.1 h.2.2.1 h.2.2.2 hf0⟩
end GroundTheory.PAdicHodge.FrobeniusLift
