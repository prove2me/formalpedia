-- Prove2me | solution 1 for GroundTheory.PAdicHodge.Robba.exists_toRobba
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T02:23:58.717284+00:00
-- url     : https://prove2.me/submissions/b0e3e1ca-e1b0-4bb5-a1d4-f928f2b3680b

import Mathlib
import Definitions.hex_7d.hex_1f.Def_GroundTheory_PAdicHodge_RobbaSeries
import Definitions.hex_41.hex_ba.Def_GroundTheory_PAdicHodge_HighIndexSingleZeroOne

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
variable (K : Type*) [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
variable {K}
open GroundTheory.PAdicHodge.Robba
namespace GroundTheory.PAdicHodge.Robba
theorem _root_.solution (f : Robba K) : ∃ (r : ℝ) (_ : Fact (r < 1)) (g : AnnulusRing.halfOpen K r),
    AnnulusRing.toRobba g = f := by
  obtain ⟨r, hr, h⟩ := f.exists_convergesAt'
  exact ⟨r, ⟨hr⟩, ⟨f.coeff, fun ρ hρ h0 => h ρ hρ.1 hρ.2 h0⟩, rfl⟩
end GroundTheory.PAdicHodge.Robba
