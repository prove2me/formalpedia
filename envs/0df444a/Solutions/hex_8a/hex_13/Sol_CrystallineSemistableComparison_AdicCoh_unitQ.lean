-- Prove2me | solution 1 for CrystallineSemistableComparison.AdicCoh.unitQ
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T19:44:52.696848+00:00
-- url     : https://prove2.me/submissions/7e640f2e-fb7e-4899-97fb-ef9483481391

import Mathlib
import Definitions.hex_8f.hex_f9.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_AdicTorsionCup_HeqOfEqCast
import Definitions.hex_56.hex_98.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_AdicTorsionCup_PrimOfOver
import Definitions.hex_31.hex_2c.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_AdicTorsionCup_TorsOfForall
import Definitions.hex_58.hex_33.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_AdicTorsionCup_CupLZeroRight

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.EtC TensorProduct
open CrystallineSemistableComparison CrystallineSemistableComparison.AdicCoh
variable (l : ℕ) [Fact l.Prime]
namespace CrystallineSemistableComparison.AdicCoh
theorem _root_.solution (k : ℕ) : IsUnit (((l ^ k : ℕ) : ℕ) : PadicAlgCl l) :=
  isUnit_iff_ne_zero.2 (Nat.cast_ne_zero.2 (pow_ne_zero k (Fact.out : l.Prime).ne_zero))
end CrystallineSemistableComparison.AdicCoh
