-- Prove2me | solution 1 for GlobalTheory.BoxPhi.exists_box_sec
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T09:59:39.521627+00:00
-- url     : https://prove2.me/submissions/fc03228e-481c-4a11-8da5-c11e99e78f6b

import Mathlib
import Definitions.hex_d4.hex_33.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_ExpandsPullOne
import Definitions.hex_c0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_ProdExpPf
import Definitions.hex_dc.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_ProdBox
import Definitions.hex_87.hex_44.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_DvrLem
import Definitions.hex_50.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ExistsBoxSec
import Theorems.hex_d3.hex_ed.Thm_P2M_GlobalTheory_BoxPhi_box_sec_val__d0554da644d3
import Theorems.hex_13.hex_eb.Thm_P2M_ReciprocityTheory_ChartRestriction_G_DVR_res_refl__cb32e03a41c1
import Theorems.hex_a3.hex_31.Thm_ReciprocityTheory_ChartRestriction_G_DVR_linCombIso_isGen
import Theorems.hex_c0.hex_42.Thm_ReciprocityTheory_ChartRestriction_G_DVR_linComb_isLB
import Theorems.hex_b2.hex_e9.Thm_ReciprocityTheory_ChartRestriction_G_DVR_rs_rs
import Theorems.hex_14.hex_c4.Thm_ReciprocityTheory_ChartRestriction_G_DVR_secOfIso_spec
import Theorems.hex_50.hex_fd.Thm_ReciprocityTheory_ChartRestriction_G_DVR_unit_cancel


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
    (s : ∀ i, LB.Sec (LB.LinComb M (φ i) ε)) : ∃ s' : LB.Sec (LB.LinComb M' φ' ε),
      ∀ (Z : Scheme.{0}) (q : Z ⟶ Y') (y : Z) (J) (J'), Good M y J → Good M' y J' →
        (∏ a, om w y J J' (q ≫ φ' a) ^ ε a).val * sval s' q y J' = ∏ i, sval (s i) (q ≫ p i) y J := by
  have hu := linCombIso_isGen w hw φ' ε
  have hA := linComb_isLB M' hM' φ' ε
  have hB := linComb_isLB _ (linComb_isLB M hM pr (fun _ => 1)) φ' ε
  refine ⟨secOfIso (boxSecGen M pr φ' ε p φ hφ s) hu hA hB, fun Z q y J J' hJ hJ' =>
    box_sec_val' w hφ _ s (fun jN jM i => inf_le_left.trans (box_le_of_comp M pr φ' (φ i) (p i) i (hφ i) jN))
      (fun jN jM => ?_) q y hJ hJ'⟩
  have hV : LB.wchart (LB.LinComb M pr (fun _ => 1)) φ' jN ⊓ LB.wchart M' φ' jM ≤
      LB.wchart M' φ' jM ⊓ LB.wchart (LB.LinComb M pr (fun _ => 1)) φ' jN := fun _ hy => ⟨hy.2, hy.1⟩
  have h₁ := congrArg (rs hV) (secOfIso_spec (boxSecGen M pr φ' ε p φ hφ s) hu hA hB jM jN)
  have h₂ := ((rs_rs _ _ _).symm.trans h₁).trans (isoCand_rs (LB.linCombIso w φ' ε) (boxSecGen M pr φ' ε p φ hφ s) jM jN hV)
  refine (unit_cancel _ _ _ _ h₂ (res_refl' _)).trans ?_
  simp only [boxSecGen, boxSecGenF]
  refine (map_prod ((Y'.presheaf.map (homOfLE _).op).hom) _ _).trans (Finset.prod_congr rfl fun i _ => ?_)
  exact rs_rs _ _ _
end GlobalTheory.BoxPhi
