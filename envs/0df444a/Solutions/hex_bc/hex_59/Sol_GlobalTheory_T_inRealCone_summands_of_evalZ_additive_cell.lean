-- Prove2me | solution 1 for GlobalTheory.T.inRealCone_summands_of_evalZ_additive_cell
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T05:12:24.461978+00:00
-- url     : https://prove2.me/submissions/db15dae6-f549-4646-8bf3-f99f12d97cb8

import Mathlib
import Definitions.hex_66.hex_57.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_InRealConeSummandsOfEvalZAdditiveCell
import Mathlib
import Definitions.hex_d6.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MarkValEqZeroOrOne
import Definitions.hex_2d.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_InRealConeSummandsOfEvalZAdditiveCellStatement
import Theorems.hex_41.hex_a1.Thm_GlobalTheory_PolFan_Mark_inRCone_of_evalZ_sum_le


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.TorRef GlobalTheory.PolFan GlobalTheory.PolFan.Mark
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (O : Type) [CommRing O] (bar : O → O) (ψ : InvFun O) (X : Type) [AddCommGroup X] [Module O X] [Module.Finite O X] (m : ℕ) (γ : Fin m → LinearMap.BilinForm ℤ X), IsCell bar ψ γ → ∀ (k : ℕ) (u : Fin k → LinearMap.BilinForm ℤ X), (∀ j, u j ∈ balForms bar X) → (∀ j y, 0 ≤ u j y y) → InRCone γ (∑ j, u j) → ψ.evalZ (∑ j, u j) ≤ ∑ j, ψ.evalZ (u j) → ∀ j, InRCone γ (u j) := by
  first | exact @GlobalTheory.PolFan.Mark.inRCone_of_evalZ_sum_le | exact GlobalTheory.PolFan.Mark.inRCone_of_evalZ_sum_le | (intros; apply GlobalTheory.PolFan.Mark.inRCone_of_evalZ_sum_le <;> assumption)
end _root_.GlobalTheory.T
