-- Prove2me | solution 1 for GlobalTheory.BoxPhi.exists_box_gen
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T10:12:15.271041+00:00
-- url     : https://prove2.me/submissions/21a6fd0f-e922-41c5-95dd-f6ef8f429a64

import Mathlib
import Definitions.hex_d4.hex_33.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_ExpandsPullOne
import Definitions.hex_c0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_ProdExpPf
import Definitions.hex_dc.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_ProdBox
import Definitions.hex_87.hex_44.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_DvrLem
import Definitions.hex_50.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ExistsBoxSec
import Theorems.hex_9e.hex_b3.Thm_GlobalTheory_BoxPhi_exists_box_sec
import Theorems.hex_fe.hex_32.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsCub_compat
import Theorems.hex_78.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_chart
import Theorems.hex_22.hex_e9.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_sval_genSec
import Theorems.hex_94.hex_33.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_sval_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.DVR ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
open scoped CategoryTheory.Obj
open GlobalTheory GlobalTheory.BoxPhi
variable {X X' Y Y' : Scheme.{0}} {M : LB X} {M' : LB X'} {j : ℕ} {pr : Fin j → (X' ⟶ X)}
namespace GlobalTheory.BoxPhi
theorem _root_.solution (hM : M.IsLB) (hM' : M'.IsLB) (w : LB.Iso M' (LB.LinComb M pr (fun _ => 1))) (hw : w.IsGen)
    {K : Type} [Fintype K] {φ' : K → (Y' ⟶ X')}
    {φ : Fin j → K → (Y ⟶ X)} {ε : K → ℤ} {p : Fin j → (Y' ⟶ Y)} (hφ : ∀ i a, φ' a ≫ pr i = p i ≫ φ i a)
    (t : ∀ i, LB.Gen (LB.LinComb M (φ i) ε)) (ht : ∀ i, (t i).IsGen) : ∃ t' : LB.Gen (LB.LinComb M' φ' ε), t'.IsGen ∧
      ∀ (Z : Scheme.{0}) (q : Z ⟶ Y') (y : Z) (J) (J'), Good M y J → Good M' y J' →
        (∏ a, om w y J J' (q ≫ φ' a) ^ ε a) * val t' q y J' = ∏ i, val (t i) (q ≫ p i) y J := by
  obtain ⟨s, hs⟩ := exists_box_sec hM hM' w hw hφ (fun i => Geo.Tor.genSec (t i) (ht i))
  have hs' : ∀ (Z : Scheme.{0}) (q : Z ⟶ Y') (y : Z) (J) (J'), Good M y J → Good M' y J' →
      sval s q y J' = ((∏ a, om w y J J' (q ≫ φ' a) ^ ε a)⁻¹ * ∏ i, val (t i) (q ≫ p i) y J).val := by
    intro Z q y J J' hJ hJ'
    rw [Units.val_mul, Units.eq_inv_mul_iff_mul_eq, hs Z q y J J' hJ hJ', Units.coe_prod]
    exact Finset.prod_congr rfl fun i _ => sval_genSec _ _ _ _ hJ
  have hu : ∀ jj, IsUnit (s.f jj) := fun jj => Y'.toRingedSpace.isUnit_of_isUnit_germ _ _ fun y hy => by
    obtain ⟨J', hJ', e⟩ := sval_trans hM' s y jj hy
    choose J hJ using fun χ : Y' ⟶ X => exists_chart hM (χ y)
    rw [hs' _ _ y J J' hJ hJ', ← Units.val_mul] at e
    exact (congrArg IsUnit ((gs_eq (𝟙 Y') y (LB.wchart M' φ' jj) hy _).symm.trans e)).mpr (Units.isUnit _)
  refine ⟨⟨fun jj => (hu jj).unit⟩, fun i j => Units.ext (s.compat i j), fun Z r z J J' hJ hJ' => ?_⟩
  rw [← eq_inv_mul_iff_mul_eq]
  exact Units.ext ((gs_unit r z _ (hJ'.mem φ' r) _).symm.trans (hs' Z r z J J' hJ hJ'))
end GlobalTheory.BoxPhi
