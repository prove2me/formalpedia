-- Prove2me | solution 1 for GlobalTheory.T.linearIndependent_cons_balancedForm_of_coord_ne_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T11:44:46.464908+00:00
-- url     : https://prove2.me/submissions/7ace5f49-186c-4673-ab71-502684f1e5a3

import Mathlib
import Definitions.hex_12.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LinearIndependentConsBalancedFormOfCoordNeZero
import Mathlib
import Definitions.hex_98.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MultCellsAmong
import Definitions.hex_9c.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsBaryStageStart
import Definitions.hex_eb.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EqZeroOfToRealRel
import Definitions.hex_02.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsSmoothAdmissibleFanOfCellMultOneCMField
import Definitions.hex_96.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LinearIndependentConsBalancedFormOfCoordNeZeroStatement
import Theorems.hex_65.hex_4d.Thm_GlobalTheory_PolFan_linearIndependent_cons_of_coord_ne_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.TorRef GlobalTheory.PolFan
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {O : Type} [CommRing O] (bar : O → O) {X : Type} [AddCommGroup X] [Module O X] {m p : ℕ}
    (δ : Fin m → balForms bar X) (β : balForms bar X) (c : Fin m → ℝ) (j : Fin m) (e : Fin p ↪ Fin m),
    LinearIndependent ℤ δ → toReal (β : LinearMap.BilinForm ℤ X) = ∑ i, c i • toReal (δ i : LinearMap.BilinForm ℤ X) →
    c j ≠ 0 → j ∉ Set.range e → LinearIndependent ℤ (Fin.cons β (fun k => δ (e k)) : Fin (p + 1) → balForms bar X) := by
  first | exact @GlobalTheory.PolFan.linearIndependent_cons_of_coord_ne_zero | exact GlobalTheory.PolFan.linearIndependent_cons_of_coord_ne_zero | (intros; apply GlobalTheory.PolFan.linearIndependent_cons_of_coord_ne_zero <;> assumption)
end _root_.GlobalTheory.T
