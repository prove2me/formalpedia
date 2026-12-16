-- Prove2me | solution 1 for GlobalTheory.T.exists_good_map_side_cover
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T13:54:54.336214+00:00
-- url     : https://prove2.me/submissions/f62a981d-be69-4aaa-b409-639cc64abef8

import Mathlib
import Definitions.hex_fe.hex_00.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsGoodMapSideCover
import Definitions.hex_78.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FiniteDimensionalCoeffF
import Definitions.hex_3b.hex_64.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsGoodMapSideCoverStatement
import Theorems.hex_75.hex_99.Thm_GlobalTheory_LvCover_side_goodMap
import Theorems.hex_5d.hex_0c.Thm_GlobalTheory_SS_Model_le_refl


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (D : Datum H) (l₁ l₂ : Level H)
    (Xo : Moduli D (GlobalTheory.LvCover.top l₁ l₂)) (Xs : Moduli D (GlobalTheory.LvCover.side l₁ l₂)) (c₁ : Coeff l₁) (c₂ : Coeff l₂)
    (Y : GlobalTheory.TorRef.GMod Xo (GlobalTheory.LvCover.coeffTop c₁ c₂)) (Ys : GlobalTheory.TorRef.GMod Xs (GlobalTheory.LvCover.coeffSide c₁ c₂)),
    ∃ r, GlobalTheory.LvCover.GoodMap (le_refl (GlobalTheory.LvCover.coeffF c₁ c₂)) Y Ys r := by
  first | exact @GlobalTheory.LvCover.side_goodMap | exact GlobalTheory.LvCover.side_goodMap | (intros; apply GlobalTheory.LvCover.side_goodMap <;> assumption)
end _root_.GlobalTheory.T
