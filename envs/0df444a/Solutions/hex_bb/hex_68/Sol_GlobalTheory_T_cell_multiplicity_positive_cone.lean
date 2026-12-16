-- Prove2me | solution 1 for GlobalTheory.T.cell_multiplicity_positive_cone
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T13:30:18.666366+00:00
-- url     : https://prove2.me/submissions/5cbc6b6a-7cb1-432b-a888-8a562c465a65

import Mathlib
import Definitions.hex_a1.hex_52.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CellMultiplicityPositiveCone
import Mathlib
import Definitions.hex_98.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MultCellsAmong
import Definitions.hex_9c.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsBaryStageStart
import Definitions.hex_eb.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EqZeroOfToRealRel
import Definitions.hex_02.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsSmoothAdmissibleFanOfCellMultOneCMField
import Definitions.hex_39.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CellMultiplicityPositiveConeStatement
import Theorems.hex_06.hex_bc.Thm_GlobalTheory_PolFan_ConsMult_cellMult_cons_eq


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
    0 < c j → (∀ i, i ∈ Set.range e ↔ i ≠ j) → 0 < cellMult bar δ →
    (cellMult bar (Fin.cons β (fun k => δ (e k)) : Fin (p + 1) → balForms bar X) : ℝ) = c j * cellMult bar δ := by
  first | exact @GlobalTheory.PolFan.ConsMult.cellMult_cons_eq | exact GlobalTheory.PolFan.ConsMult.cellMult_cons_eq | (intros; apply GlobalTheory.PolFan.ConsMult.cellMult_cons_eq <;> assumption)
end _root_.GlobalTheory.T
