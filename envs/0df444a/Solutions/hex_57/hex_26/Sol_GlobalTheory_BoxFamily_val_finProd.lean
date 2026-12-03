-- Prove2me | solution 1 for GlobalTheory.BoxFamily.val_finProd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T07:05:56.238604+00:00
-- url     : https://prove2.me/submissions/6f72293d-95a1-49b0-8aec-90ebc764d223

import Mathlib
import Definitions.hex_d4.hex_33.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_ExpandsPullOne
import Definitions.hex_c0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_ProdExpPf
import Definitions.hex_dc.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_ProdBox
import Definitions.hex_87.hex_44.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_DvrLem
import Definitions.hex_ed.hex_91.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ExistsBoxPullGen
import Theorems.hex_41.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gm_res


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.DVR ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
open scoped CategoryTheory.Obj
open GlobalTheory GlobalTheory.BoxFamily
variable {X X' Y Y' Z : Scheme.{0}} {M : LB X} {M' : LB X'} {j : ℕ} {pr : Fin j → (X' ⟶ X)}
namespace GlobalTheory.BoxFamily
theorem _root_.solution {I K : Type} [Fintype I] [Fintype K] (φ : I → K → (Y ⟶ X)) (ε : I → K → ℤ)
    (t : ∀ i, LB.Gen (LB.LinComb M (φ i) (ε i))) (r : Z ⟶ Y) (y : Z) {J} (hJ : Good M y J) :
    val (GeneratorPullback.finProdGen M φ ε t) r y J = ∏ i, val (t i) r y J :=
  (map_prod _ _ _).trans (Finset.prod_congr rfl fun _ _ =>
    gm_res r y _ (hJ.mem (fun p : I × K => φ p.1 p.2) r) _)
end GlobalTheory.BoxFamily
