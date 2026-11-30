-- Prove2me | solution 1 for GlobalTheory.GtCoordCompare.exists_img_of_fn
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T10:54:12.813408+00:00
-- url     : https://prove2.me/submissions/1d350d2f-f281-4b8c-8756-f24da5212d6b

import Mathlib
import Definitions.hex_26.hex_be.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_DegUnif
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_6e.hex_57.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_CubeVal
import Definitions.hex_e6.hex_60.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_RosVal
import Definitions.hex_46.hex_90.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_DivCalc
import Definitions.hex_fe.hex_3c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_FamMod
import Definitions.hex_c0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_ProdExpPf
import Definitions.hex_ef.hex_0d.Def_Development_AbelianVarietyTheory_BlockTheory_UniformisationCharts_CanonicalRigidImages
import Definitions.hex_05.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_InvariantFunctionsDescend
import Definitions.hex_f1.hex_44.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_IsAffineOpenAndBijectiveOfWeightUnits
import Definitions.hex_98.hex_56.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_GlobalFnsHolds
import Definitions.hex_e7.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_HomBaseChangeBijectiveOfLeNilradical
import Definitions.hex_dd.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsRatioPoints
import Definitions.hex_23.hex_80.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsMemCommonChart
import Definitions.hex_7a.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_TorusStableAffineOpenFunctionsWeightGraded
import Definitions.hex_cf.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_LocallyTrivialTorusQuotientFlatSurjectiveCosets
import Definitions.hex_18.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_IsAbelianSchemeThick
import Definitions.hex_af.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_FlatSurjectiveKernel
import Theorems.hex_9c.hex_2b.Thm_GlobalTheory_GtCoordCompare_trF_cancel
import Theorems.hex_a0.hex_5a.Thm_GlobalTheory_GtCoordCompare_ext_open
import Theorems.hex_e7.hex_c5.Thm_P2M_GlobalTheory_GtCoordCompare_gs_zero__5e7fd11b5d67
import Theorems.hex_34.hex_b9.Thm_P2M_GlobalTheory_GtCoordCompare_comp___d03752202b0c
import Theorems.hex_d3.hex_60.Thm_GlobalTheory_GtCoordCompare_mem_of_comp
import Theorems.hex_af.hex_14.Thm_GlobalTheory_GtCoordCompare_gm_locU
import Theorems.hex_ea.hex_a1.Thm_P2M_GlobalTheory_GtCoordCompare_mem_wchart___8e22e4246bf5
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_41.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gm_res
import Theorems.hex_19.hex_9f.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gs_appLE
import Theorems.hex_bd.hex_47.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_trF_trans
import Theorems.hex_41.hex_df.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_one


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.UU GlobalTheory.IndefiniteRowSideFullHecke.CanonicalRigidImages
open GlobalTheory GlobalTheory.GtCoordCompare
variable {Y G B : Scheme.{0}} {L : LB Y} {K : Type} [Fintype K] (q : G ⟶ B) {φ : K → (B ⟶ Y)} {φ' : K → (G ⟶ Y)}
  {ε ε' : K → ℤ}
variable {q} {x : LB.Gen (LB.LinComb L φ' ε')} {V : B.Opens}
namespace GlobalTheory.GtCoordCompare
theorem _root_.solution (hL : L.IsLB) (hx : x.IsGen) (hε : ∀ k, ε' k = -ε k) (hφ : ∀ k, φ' k = q ≫ φ k)
    {j₀ : K → L.ι} (h : V ≤ LB.wchart L φ j₀) (c : Γ(B, V)) :
    ∃ s : LB.Sec (LB.LinComb L (fun k => V.ι ≫ φ k) ε),
      Img q x V s ((q.app V).hom c * (locU hφ x h).val) ∧ (s.f j₀ = 0 → c = 0) := by
  obtain ⟨f, hf⟩ : ∃ f : ∀ j, Γ(V.toScheme, LB.wchart L (fun k => V.ι ≫ φ k) j), ∀ (Z : Scheme.{0})
      (r : Z ⟶ V.toScheme) (z : Z) j, r z ∈ LB.wchart L (fun k => V.ι ≫ φ k) j →
      gs r z _ (f j) = (trF (fun k => V.ι ≫ φ k) ε r z j j₀).val * gs (r ≫ V.ι) z V c :=
    ⟨fun j => (res (V := LB.wchart L (fun k => V.ι ≫ φ k) j) (le_inf le_rfl fun y _ => mem_wchart_ι h y)
        ((LB.LinComb L (fun k => V.ι ≫ φ k) ε).g j j₀)).val * (V.ι.appLE V _ (fun y _ => y.2)).hom c,
      fun Z r z j hj => (gs_mul r z _ hj _ _).trans (congrArg₂ (· * ·) ((gs_unit r z _ hj _).trans
        (congrArg Units.val ((gm_res r z _ hj _).trans (gm_linComb L _ ε r z j j₀ hj (mem_wchart_ι h _)))))
        (gs_appLE V.ι V _ _ r z hj c))⟩
  refine ⟨⟨f, fun j j' => fn_ext fun y hy => ?_⟩, fun Z r g e z j hj => ?_, fun h0 => ext_open fun y => ?_⟩
  · refine ((gs_res (𝟙 _) y _ hy _).trans (hf _ _ y j hy.1)).trans (Eq.trans ?_ ((gs_mul (𝟙 _) y _ hy _ _).trans
      (congrArg₂ (· * ·) ((gs_unit (𝟙 _) y _ hy _).trans
        (congrArg Units.val (gm_linComb L _ ε (𝟙 _) y j j' hy.1 hy.2)))
        ((gs_res (𝟙 _) y _ hy _).trans (hf _ _ y j' hy.2)))).symm)
    rw [← trF_trans hL _ ε (𝟙 _) y hy.1 hy.2 (mem_wchart_ι h _), Units.val_mul, _root_.mul_assoc]
    rfl
  · have m := mem_of_comp e z
    refine Eq.trans ?_ (congrArg (· * _) (hf Z r z j hj)).symm
    rw [gs_mul _ z _ m, gs_pull _ q z V m, gs_unit _ z _ m, gm_locU _ _ _ _ z m,
      gen_trans hx g z (mem_congr (comp_φ hφ e) hj) (preimage_le hφ h m), Units.val_mul, mul_comm _ (gs (r ≫ _) z V c),
      _root_.mul_assoc, ← _root_.mul_assoc (Units.val _), ← Units.val_mul, trF_cancel (comp_φ hφ e) hε,
      Units.val_one, _root_.one_mul, e]
  · have E := hf _ (𝟙 _) y j₀ (mem_wchart_ι h _)
    have h0' : f j₀ = 0 := h0
    rw [h0', gs_zero' _ y _ (mem_wchart_ι h _), Category.id_comp] at E
    exact ((Units.mul_right_eq_zero _).1 E.symm).trans (gs_zero' V.ι y V y.2).symm
end GlobalTheory.GtCoordCompare
