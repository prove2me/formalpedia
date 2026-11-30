-- Prove2me | solution 1 for CrystallineSemistableComparison.AdicCoh.cup_ex
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T19:38:30.553604+00:00
-- url     : https://prove2.me/submissions/9b64aadd-5f4f-4620-917b-24ba61ee6600

import Mathlib
import Definitions.hex_15.hex_65.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_EtSide
import Definitions.hex_24.hex_6e.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_AdicTorsionCup_PowNsmulEqZero
import Definitions.hex_b8.hex_ba.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_AdicTorsionCup_CupCastRight
import Theorems.hex_8f.hex_e1.Thm_CrystallineSemistableComparison_AdicCoh_cup_mem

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
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.EtC
open CrystallineSemistableComparison CrystallineSemistableComparison.AdicCoh
variable (l : ℕ) [Fact l.Prime]
variable {l} {K : IntermediateField ℚ_[l] (PadicAlgCl l)}
namespace CrystallineSemistableComparison.AdicCoh
theorem _root_.solution (hI : ZIn) (M : Model l K) {i j : ℕ} (x : M.T i) (y : M.T j) : ∃ z, M.CupT x y z :=
  ⟨⟨_, cup_mem l hI M.spc (by push_cast; rfl) (add_zero 0) x y⟩, fun _ => rfl⟩
end CrystallineSemistableComparison.AdicCoh
