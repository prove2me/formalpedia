-- Prove2me | solution 1 for GlobalTheory.T.spanRank_le_of_inRealCone_polyhedralCell
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T11:44:58.774414+00:00
-- url     : https://prove2.me/submissions/8fd50037-de6f-419e-9be9-94fddde7a4e0

import Mathlib
import Definitions.hex_52.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SpanRankLeOfInRealConePolyhedralCell
import Mathlib
import Definitions.hex_d6.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MarkValEqZeroOrOne
import Definitions.hex_f7.hex_15.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SpanRankLeOfInRealConePolyhedralCellStatement
import Theorems.hex_16.hex_d7.Thm_GlobalTheory_PolFan_genRank_le_of_inRCone_cell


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
theorem _root_.solution : ∀ (O : Type) [CommRing O] (bar : O → O) (ψ : InvFun O) (X : Type) [AddCommGroup X] [Module O X] [Module.Finite O X] (m n : ℕ) (γ : Fin m → LinearMap.BilinForm ℤ X) (v : Fin n → LinearMap.BilinForm ℤ X), IsCell bar ψ γ → (∀ j, v j ∈ balForms bar X) → (∀ j y, 0 ≤ v j y y) → (∀ j, InRCone γ (v j)) → genRank v ≤ genRank γ := by
  first | exact @GlobalTheory.PolFan.genRank_le_of_inRCone_cell | exact GlobalTheory.PolFan.genRank_le_of_inRCone_cell | (intros; apply GlobalTheory.PolFan.genRank_le_of_inRCone_cell <;> assumption)
end _root_.GlobalTheory.T
