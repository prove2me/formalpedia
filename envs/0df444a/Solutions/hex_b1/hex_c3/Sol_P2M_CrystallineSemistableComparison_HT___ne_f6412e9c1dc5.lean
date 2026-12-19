-- Prove2me | solution 1 for P2M_CrystallineSemistableComparison_HT___ne_f6412e9c1dc5
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-19T01:37:45.49013+00:00
-- url     : https://prove2.me/submissions/209a34f7-c61c-4c5d-bbea-55bb390ff7a2

import Mathlib
import Definitions.hex_d9.hex_18.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_HodgeTateResidues_IsFirstChernClassInFamily
import Definitions.hex_0c.hex_f3.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_TranscendentalPeriodUnits_IsUOfIsUnit
import Definitions.hex_56.hex_98.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_AdicTorsionCup_PrimOfOver
import Definitions.hex_a4.hex_77.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_HodgeTateResidues_SmoothQ
import Theorems.hex_33.hex_8a.Thm_DeRhamTwist_Twist_tQ_ne
import Theorems.hex_dc.hex_c3.Thm_P2M_CrystallineSemistableComparison__D_tQ_ada36fdc053f
import Theorems.hex_e4.hex_ff.Thm_P2M_DeRhamTwist_Twist__D_tQ_18fbee196a1b
import Theorems.hex_07.hex_7e.Thm_P2M_Formalism_BasicNotions_CmpTie_Compat__D_7a1f5880eda7


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry GroundTheory.PAdicHodge DeRhamPotentiallySemistable.DRPst
open CrystallineSemistableComparison CrystallineSemistableComparison.HT
variable {l : ℕ} [Fact l.Prime] {K : IntermediateField ℚ_[l] (PadicAlgCl l)}
namespace CrystallineSemistableComparison.HT
theorem _root_.solution (g : PadicAlgCl l ≃ₐ[ℚ_[l]] PadicAlgCl l) : period_ring_base.χ g ≠ 0 := by
  intro h0
  have h1 := σD_tQ (l := l) g
  rw [h0, map_zero, zero_mul, map_eq_zero_iff _ (Formalism.Per6.σD g).injective] at h1
  exact DeRhamTwist.Twist.tQ_ne h1
end CrystallineSemistableComparison.HT
