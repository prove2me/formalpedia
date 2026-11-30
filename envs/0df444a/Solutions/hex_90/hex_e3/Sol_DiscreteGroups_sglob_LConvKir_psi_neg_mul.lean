-- Prove2me | solution 1 for DiscreteGroups.sglob.LConvKir.psi_neg_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T07:23:27.590734+00:00
-- url     : https://prove2.me/submissions/045f7e3e-9b2a-41b8-a404-b1e246dd0a23

import Mathlib
import Definitions.hex_0b.hex_d3.Def_Development_DiscreteGroups_GlobalIrreducibility_ContinuousKinv2
import Definitions.hex_3e.hex_13.Def_Development_DiscreteGroups_GlobalIrreducibility_LConvKirC

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option linter.style.longLine false
open Matrix GlobalTheory.SmGL GlobalTheory.Whittaker GlobalTheory.LocLanglands GlobalTheory.PRep
open DiscreteGroups DiscreteGroups.sglob DiscreteGroups.sglob.LConvKir
variable {k : Type} [Field k]
namespace DiscreteGroups.sglob.LConvKir
theorem _root_.solution (ψ : AddChar k Circle) (t : k) : ((ψ (-t) : Circle) : ℂ) * (ψ t : ℂ) = 1 := by
  rw [← Circle.coe_mul, ← AddChar.map_add_eq_mul, neg_add_cancel, AddChar.map_zero_eq_one, Circle.coe_one]
end DiscreteGroups.sglob.LConvKir
