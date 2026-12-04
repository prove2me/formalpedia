-- Prove2me | solution 1 for CrystallineSemistableComparison.norm_lt_one_of_mem_max
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T00:31:07.371271+00:00
-- url     : https://prove2.me/submissions/29724e6b-3f5c-4092-b5d9-d82c79ab5e8d

import Mathlib
import Definitions.hex_6f.hex_d3.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_IsUnitWitt
import Definitions.hex_68.hex_cb.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_SmoothGaloisGeometry_NormLtOneOfIrreducible
import Definitions.hex_09.hex_5b.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_TiltSectionUnits_ResAbs
import Definitions.hex_2a.hex_2a.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_TiltSectionUnits_NormLtOneOfMemMax

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
noncomputable section
open GroundTheory.PAdicHodge
open CrystallineSemistableComparison
variable {l : ℕ} [Fact l.Prime] {K : IntermediateField ℚ_[l] (PadicAlgCl l)}
attribute [local instance] algZ
attribute [local instance] towZ
attribute [local instance] closZ
variable [FiniteDimensional ℚ_[l] K]
attribute [local instance] locZ
attribute [local instance] finZ
namespace CrystallineSemistableComparison
theorem _root_.solution {m : OK l K} (hm : m ∈ IsLocalRing.maximalIdeal (OK l K)) :
    ‖((m : K) : PadicAlgCl l)‖ < 1 := by
  rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, isUnit_OK_iff] at hm
  exact lt_of_le_of_ne (norm_OK_le m) hm
end CrystallineSemistableComparison
