-- Prove2me | solution 1 for DiscreteGroups.T1.G.CP.cp_supp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-09T17:38:01.58242+00:00
-- url     : https://prove2.me/submissions/a9185041-fcdf-49c5-a59d-6f100f89b8f6

import Definitions.hex_a3.hex_ce.Def_Development_DiscreteGroups_PiInvariants_CompactSupportTwists_CuspPair
import Definitions.hex_63.hex_49.Def_Development_DiscreteGroups_PiInvariants_CompactSupportTwists_CuspPairB
import Theorems.hex_33.hex_30.Thm_DiscreteGroups_T1_G_CP_bound_of_hasCompactSupport

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option linter.all false
noncomputable section
open NumberField Matrix MeasureTheory
open GlobalTheory.CuspRep GlobalTheory.UnitaryBC PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.E PositivityTheory.Rg.BcB.Desc
open scoped Pointwise
open DiscreteGroups DiscreteGroups.T1 DiscreteGroups.T1.G DiscreteGroups.T1.G.CP
attribute [local instance] borelH
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ}
namespace DiscreteGroups.T1.G.CP
theorem _root_.solution (D : Dom E n 0) (hvol : ∀ R : ℝ, D.ν {x | |ldet x| ≤ R} < ⊤) {u : ℝ → ℂ}
    (hus : HasCompactSupport u) : D.ν {x | u (ldet x) ≠ 0} < ⊤ := by
  obtain ⟨R0, hR0⟩ := bound_of_hasCompactSupport hus
  exact lt_of_le_of_lt (measure_mono fun x hx => hR0 _ hx) (hvol R0)
end DiscreteGroups.T1.G.CP
