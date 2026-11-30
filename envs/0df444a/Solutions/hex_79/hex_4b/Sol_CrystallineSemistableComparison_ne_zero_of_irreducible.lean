-- Prove2me | solution 1 for CrystallineSemistableComparison.ne_zero_of_irreducible
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T19:08:11.997063+00:00
-- url     : https://prove2.me/submissions/9ccfd58e-0761-484f-8ae6-1cc0b764f7eb

import Mathlib
import Definitions.hex_c8.hex_bf.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_HarishChandraFormulaStatement
import Definitions.hex_68.hex_cb.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_SmoothGaloisGeometry_NormLtOneOfIrreducible

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Polynomial
open CrystallineSemistableComparison
variable {l : ℕ} [Fact l.Prime] {K : IntermediateField ℚ_[l] (PadicAlgCl l)}
namespace CrystallineSemistableComparison
theorem _root_.solution {ϖ : OK l K} (h : Irreducible ϖ) : ((ϖ : K) : PadicAlgCl l) ≠ 0 := by
  intro e
  apply h.ne_zero
  exact Subtype.ext (Subtype.ext e)
end CrystallineSemistableComparison
