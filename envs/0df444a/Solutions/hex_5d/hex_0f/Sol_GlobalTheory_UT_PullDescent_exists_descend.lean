-- Prove2me | solution 1 for GlobalTheory.UT.PullDescent.exists_descend
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T08:12:06.487437+00:00
-- url     : https://prove2.me/submissions/6c33d77c-e0e6-475b-92ad-80738c826e09

import Mathlib
import Definitions.hex_ef.hex_c2.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ExistsZeroGt
import Definitions.hex_3d.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_DataRigidSt
import Definitions.hex_87.hex_44.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_DvrLem
import Definitions.hex_c8.hex_0f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsMonHomOfMul
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_e7.hex_30.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_ThetaVV
import Definitions.hex_1f.hex_75.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_PhiGenPf
import Definitions.hex_d9.hex_85.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_PullGenPf
import Definitions.hex_9c.hex_0d.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_TXFrame
import Definitions.hex_dc.hex_75.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_RigidifiedIsoRespectsCubeAndSymmetry
import Definitions.hex_ae.hex_82.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ComparisonTorusInvariant
import Definitions.hex_5c.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_UniformisationPolarisationsAgreeAtLevel
import Definitions.hex_ba.hex_09.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_RelAmpleIffVeryAmpleBy
import Definitions.hex_1c.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_EqTopOfClosedFibre
import Definitions.hex_91.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ConnectedSpaceThickening
import Definitions.hex_08.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_EqTopOfThick
import Theorems.hex_71.hex_b8.Thm_GlobalTheory_AbLaw_CechOne_kerEquiv_val
import Theorems.hex_1f.hex_29.Thm_GlobalTheory_AbLaw_SecOnR_baseChangeEquiv_tmul
import Theorems.hex_90.hex_7a.Thm_GlobalTheory_AbLaw_cechLBBaseChangeIso_hom
import Theorems.hex_5e.hex_69.Thm_GlobalTheory_Descent_freeIso_hom
import Theorems.hex_64.hex_27.Thm_GlobalTheory_GrSum_map_of
import Theorems.hex_a6.hex_ec.Thm_GlobalTheory_LB_pullbackIso_hom
import Theorems.hex_b1.hex_ea.Thm_GlobalTheory_LevelComparison_exists_unit_descend
import Theorems.hex_72.hex_3a.Thm_GlobalTheory_LevelComparison_unit_ext_of_flat
import Theorems.hex_f3.hex_c6.Thm_GlobalTheory_QCoh_germLinear_apply
import Theorems.hex_45.hex_23.Thm_GlobalTheory_QCoh_homAppLinear_apply
import Theorems.hex_7d.hex_4e.Thm_GlobalTheory_QCoh_resBasicOpen_apply
import Theorems.hex_1b.hex_0a.Thm_GlobalTheory_QCoh_resLinear_apply
import Theorems.hex_29.hex_73.Thm_GlobalTheory_UU_mem_kSubgroup
import Theorems.hex_74.hex_24.Thm_GlobalTheory_WeierstrassCurve_affineMap_affineX
import Theorems.hex_0a.hex_35.Thm_GlobalTheory_WeierstrassCurve_affineMap_affineY
import Theorems.hex_98.hex_04.Thm_GlobalTheory_WeierstrassCurve_affineMap_algebraMap
import Theorems.hex_dc.hex_75.Thm_GlobalTheory_WeierstrassCurve_affinePointEquiv_apply
import Theorems.hex_e2.hex_74.Thm_GlobalTheory_WeierstrassCurve_affinePointEquiv_symm_zeroOver
import Theorems.hex_4f.hex_1f.Thm_GlobalTheory_WeierstrassCurve_ofAffinePoint_some
import Theorems.hex_cf.hex_a0.Thm_GlobalTheory_WeierstrassCurve_ofAffinePoint_toAffineLift
import Theorems.hex_68.hex_1c.Thm_GlobalTheory_WeierstrassCurve_ofAffinePoint_zero
import Theorems.hex_24.hex_29.Thm_GlobalTheory_WeierstrassCurve_originMap_algebraMap
import Theorems.hex_91.hex_17.Thm_GlobalTheory_WeierstrassCurve_originMap_originW
import Theorems.hex_f1.hex_d7.Thm_GlobalTheory_WeierstrassCurve_originMap_originZ
import Theorems.hex_75.hex_29.Thm_GlobalTheory_WeierstrassCurve_projectivePointEquiv_apply
import Theorems.hex_cc.hex_23.Thm_GlobalTheory_WeierstrassCurve_projectivePointEquiv_symm_zeroOver
import Theorems.hex_1a.hex_63.Thm_GlobalTheory_Wick_dividedContraction_one
import Theorems.hex_8e.hex_d0.Thm_GlobalTheory_locCubeMap_app_toLocCube
import Theorems.hex_86.hex_4e.Thm_GlobalTheory_locCubeMap_id
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_41.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gm_res
import Theorems.hex_84.hex_65.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_of
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.AbLaw.CechOne.kerEquiv_val
attribute [local simp] GlobalTheory.AbLaw.SecOnR.baseChangeEquiv_tmul
attribute [local simp] GlobalTheory.AbLaw.cechLBBaseChangeIso_hom
attribute [local simp] GlobalTheory.Descent.freeIso_hom
attribute [local simp] GlobalTheory.GrSum.map_of
attribute [local simp] GlobalTheory.LB.pullbackIso_hom
attribute [local simp] GlobalTheory.QCoh.germLinear_apply
attribute [local simp] GlobalTheory.QCoh.homAppLinear_apply
attribute [local simp] GlobalTheory.QCoh.resBasicOpen_apply
attribute [local simp] GlobalTheory.QCoh.resLinear_apply
attribute [local simp] GlobalTheory.UU.mem_kSubgroup
attribute [local simp] GlobalTheory.WeierstrassCurve.affineMap_affineX
attribute [local simp] GlobalTheory.WeierstrassCurve.affineMap_affineY
attribute [local simp] GlobalTheory.WeierstrassCurve.affineMap_algebraMap
attribute [local simp] GlobalTheory.WeierstrassCurve.affinePointEquiv_apply
attribute [local simp] GlobalTheory.WeierstrassCurve.affinePointEquiv_symm_zeroOver
attribute [local simp] GlobalTheory.WeierstrassCurve.ofAffinePoint_some
attribute [local simp] GlobalTheory.WeierstrassCurve.ofAffinePoint_toAffineLift
attribute [local simp] GlobalTheory.WeierstrassCurve.ofAffinePoint_zero
attribute [local simp] GlobalTheory.WeierstrassCurve.originMap_algebraMap
attribute [local simp] GlobalTheory.WeierstrassCurve.originMap_originW
attribute [local simp] GlobalTheory.WeierstrassCurve.originMap_originZ
attribute [local simp] GlobalTheory.WeierstrassCurve.projectivePointEquiv_apply
attribute [local simp] GlobalTheory.WeierstrassCurve.projectivePointEquiv_symm_zeroOver
attribute [local simp] GlobalTheory.Wick.dividedContraction_one
attribute [local simp] GlobalTheory.locCubeMap_app_toLocCube
attribute [local simp] GlobalTheory.locCubeMap_id



set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.DVR
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.UT
noncomputable section
open GlobalTheory GlobalTheory.UT GlobalTheory.UT.PullDescent
variable {X Y Y₃ E B G P S₀ : Scheme.{0}} {K K' : Type} [Fintype K] [Fintype K'] {ε : K → ℤ}
namespace GlobalTheory.UT.PullDescent
theorem _root_.solution {M : LB B} (hM : M.IsLB) (q : E ⟶ Y) [Flat q] [Surjective q] [QuasiCompact q]
    (ψ : K → (Y ⟶ B)) (t : LB.Gen (LB.LinComb M (fun k => q ≫ ψ k) ε)) (ht : t.IsGen)
    (h : ∀ (Z : Scheme.{0}) (g₁ g₂ : Z ⟶ E) (z : Z) (J), Good M z J → g₁ ≫ q = g₂ ≫ q →
      val t g₁ z J = val t g₂ z J) :
    ∃ s : LB.Gen (LB.LinComb M ψ ε), s.IsGen ∧ ∀ (Z : Scheme.{0}) (r : Z ⟶ E) (z : Z) (J), Good M z J →
      val s (r ≫ q) z J = val t r z J := by
  have hW : ∀ j : K → M.ι, q ⁻¹ᵁ LB.wchart M ψ j ≤ LB.wchart M (fun k => q ≫ ψ k) j := fun j x hx =>
    Set.mem_iInter.2 fun k => Set.mem_iInter.1 hx k
  have hs : ∀ j : K → M.ι, ∀ (Z : Scheme.{0}) (g₁ g₂ : Z ⟶ E) (z : Z), g₁ ≫ q = g₂ ≫ q →
      q (g₂ z) ∈ LB.wchart M ψ j → gm g₁ z (LB.wchart M (fun k => q ≫ ψ k) j) (t.s j) =
        gm g₂ z (LB.wchart M (fun k => q ≫ ψ k) j) (t.s j) := by
    intro j Z g₁ g₂ z e hz
    obtain ⟨J, hJ⟩ := GlobalTheory.UU.exists_good_pt hM z
    have e' : ∀ k, g₁ ≫ q ≫ ψ k = g₂ ≫ q ≫ ψ k := fun k => by rw [← Category.assoc, e, Category.assoc]
    have hq : q (g₁ z) = q (g₂ z) := by
      have := congrArg (fun f : Z ⟶ Y => f z) e
      simpa using this
    have h₁ : g₁ z ∈ LB.wchart M (fun k => q ≫ ψ k) j := hW j (show q (g₁ z) ∈ LB.wchart M ψ j from hq ▸ hz)
    have h₂ : g₂ z ∈ LB.wchart M (fun k => q ≫ ψ k) j := hW j hz
    rw [gen_trans ht g₁ z h₁ (Good.mem hJ _ g₁), gen_trans ht g₂ z h₂ (Good.mem hJ _ g₂)]
    have hv := h Z g₁ g₂ z J hJ e
    have hr : trF (fun k => q ≫ ψ k) ε g₁ z j (fun k => J (g₁ ≫ q ≫ ψ k)) =
        trF (fun k => q ≫ ψ k) ε g₂ z j (fun k => J (g₂ ≫ q ≫ ψ k)) := by
      have hJ' : (fun k => J (g₁ ≫ q ≫ ψ k)) = (fun k => J (g₂ ≫ q ≫ ψ k)) := funext fun k => by rw [e' k]
      rw [hJ']
      simp only [trF, e']
    exact congrArg₂ (· * ·) hr hv
  choose S hS using fun j => GlobalTheory.LevelComparison.exists_unit_descend q (LB.wchart M ψ j) _ (hW j) (t.s j) (hs j)
  refine ⟨⟨S⟩, ?_, ?_⟩
  · intro i j
    apply GlobalTheory.LevelComparison.unit_ext_of_flat q
    intro x hx
    have hi : q x ∈ LB.wchart M ψ i := hx.1
    have hj : q x ∈ LB.wchart M ψ j := hx.2
    have Si := hS i E (𝟙 E) x hi
    have Sj := hS j E (𝟙 E) x hj
    rw [Category.id_comp] at Si Sj
    rw [map_mul, gm_res q x _ hx, gm_res q x _ hx]
    change gm q x (LB.wchart M ψ i) (S i) = gm q x (LB.wchart M ψ i ⊓ LB.wchart M ψ j) ((LB.LinComb M ψ ε).g i j) *
      gm q x (LB.wchart M ψ j) (S j)
    rw [Si, Sj, gm_linComb M ψ ε q x i j hi hj,
      gen_trans ht (𝟙 E) x (hW i hi) (hW j hj)]
    simp only [trF, Category.id_comp]
  · intro Z r z J hJ
    have hm : q (r z) ∈ LB.wchart M ψ (fun k => J ((r ≫ q) ≫ ψ k)) := Good.mem hJ ψ (r ≫ q)
    rw [val_of (φ := ψ) _ (r ≫ q) z J (fun k => J ((r ≫ q) ≫ ψ k)) (fun k => rfl), hS _ Z r z hm,
      val_of t r z J (fun k => J ((r ≫ q) ≫ ψ k)) (fun k => by simp only [Category.assoc])]
end GlobalTheory.UT.PullDescent
