-- Prove2me | solution 1 for GlobalTheory.GtDescent.exists_gen_extend
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T11:28:55.509691+00:00
-- url     : https://prove2.me/submissions/e289a2c9-c307-4cf3-a889-de227eabee34

import Mathlib
import Definitions.hex_79.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ThickenedPointToTorusExtensionGenerator
import Definitions.hex_d9.hex_01.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsUniqueIsPointOfDualNumber
import Definitions.hex_f2.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsUnitCharts
import Definitions.hex_5d.hex_4a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ToStkAInjective
import Definitions.hex_ff.hex_a9.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_LBLocalC
import Definitions.hex_c8.hex_0f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsMonHomOfMul
import Definitions.hex_c1.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_IsAdicCompleteOfNe
import Theorems.hex_c4.hex_3a.Thm_GlobalTheory_GtDescent_gm_scaleGen
import Theorems.hex_39.hex_e4.Thm_GlobalTheory_GtDescent_scaleGen_isGen
import Theorems.hex_56.hex_5e.Thm_GlobalTheory_GtDescent_gm_transfer
import Theorems.hex_37.hex_bc.Thm_GlobalTheory_GtDescent_mem_wchart_of_eq
import Theorems.hex_96.hex_b7.Thm_GlobalTheory_GtDescent_valR_spMap_fn
import Theorems.hex_9b.hex_e4.Thm_ReciprocityTheory_ChartRestriction_G_DVR_exists_gen_of_local
import Theorems.hex_7f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_DVR_scaleGen_isGen
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_41.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gm_res
import Theorems.hex_c5.hex_37.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_toStkA_valR
import Theorems.hex_f9.hex_01.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_top_le_iff_cpt
import Theorems.hex_84.hex_65.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_of


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.GtDescent
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.DVR ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
variable {X Y Y' Z : Scheme.{0}} {L : LB X} {K K' : Type} [Fintype K] [Fintype K']
namespace GlobalTheory.GtDescent
theorem _root_.solution {W F : Type} [CommRing W] [IsLocalRing W] [Field F] (hL : L.IsLB) (κ : W →+* F)
    {φ' : K → (Sp W ⟶ X)} {φ : K → (Sp F ⟶ X)} {ε : K → ℤ} (hφ : ∀ k, spMap κ ≫ φ' k = φ k)
    (s : LB.Gen (LB.LinComb L φ ε)) (hs : s.IsGen) (j : K → L.ι) (hj : ⊤ ≤ LB.wchart L φ' j) (a : Wˣ)
    (ha : κ a = valR (𝟙 (Sp F)) (LB.wchart L φ j) (s.s j).val) :
    ∃ s' : LB.Gen (LB.LinComb L φ' ε), s'.IsGen ∧
      ∀ z J, Good L z J → val s' (spMap κ) z J = val s (𝟙 _) z J := by
  obtain ⟨t, ht⟩ := exists_gen_of_local L hL φ' ε
  let A : Γ(Sp W, ⊤)ˣ := Units.map (Scheme.ΓSpecIso (CommRingCat.of W)).inv.hom.toMonoidHom a
  let c : Γ(Sp W, ⊤)ˣ := res hj (t.s j)
  have hr : ∀ k, spMap κ ≫ φ' k = 𝟙 _ ≫ φ k := fun k => (hφ k).trans (Category.id_comp _).symm
  refine ⟨scaleGen t (A * c⁻¹), scaleGen_isGen t ht _, fun z J hJ => ?_⟩
  obtain rfl : z = cpt F := Subsingleton.elim (α := PrimeSpectrum F) _ _
  have hm : spMap κ (cpt F) ∈ LB.wchart L φ' j := hj trivial
  rw [val_of s (𝟙 _) _ J (fun k => J (spMap κ ≫ φ' k)) (fun k => by rw [hr k])]
  refine gm_transfer (scaleGen_isGen t ht _) hs (spMap κ) (𝟙 _) hr _ hm (hJ.mem φ' _) ?_
  have e1 := gm_scaleGen (M := LB.LinComb L φ' ε) t (A * c⁻¹) (spMap κ) (cpt F) j hm
  have e2 : gm (spMap κ) (cpt F) ⊤ c = gm (spMap κ) (cpt F) (LB.wchart L φ' j) (t.s j) := gm_res _ _ hj trivial _
  refine e1.trans ?_
  rw [map_mul, map_inv, e2]
  refine (inv_mul_cancel_right _ _).trans (Units.ext ?_)
  exact (toStkA_valR (spMap κ) ⊤ (cpt F) le_top A).symm.trans ((congrArg _ ((valR_spMap_fn κ a).trans ha)).trans
    (toStkA_valR (𝟙 (Sp F)) _ (cpt F) ((top_le_iff_cpt _ _).2 (mem_wchart_of_eq _ _ hr _ hm)) (s.s j)))
end GlobalTheory.GtDescent
