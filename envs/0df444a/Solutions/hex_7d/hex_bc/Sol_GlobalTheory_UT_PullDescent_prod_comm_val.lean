-- Prove2me | solution 1 for GlobalTheory.UT.PullDescent.prod_comm_val
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T09:48:41.211075+00:00
-- url     : https://prove2.me/submissions/16cf0d97-39f9-4f02-9406-26b6a3f0e39d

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
import Theorems.hex_0c.hex_d8.Thm_GlobalTheory_UT_PullDescent_exists_prod
import Theorems.hex_71.hex_b8.Thm_GlobalTheory_AbLaw_CechOne_kerEquiv_val
import Theorems.hex_1f.hex_29.Thm_GlobalTheory_AbLaw_SecOnR_baseChangeEquiv_tmul
import Theorems.hex_90.hex_7a.Thm_GlobalTheory_AbLaw_cechLBBaseChangeIso_hom
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_5e.hex_69.Thm_GlobalTheory_Descent_freeIso_hom
import Theorems.hex_64.hex_27.Thm_GlobalTheory_GrSum_map_of
import Theorems.hex_a6.hex_ec.Thm_GlobalTheory_LB_pullbackIso_hom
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
import Theorems.hex_30.hex_3e.Thm_ReciprocityTheory_ChartRestriction_G_DVR_invGen_isGen_of_isGen
import Theorems.hex_08.hex_74.Thm_ReciprocityTheory_ChartRestriction_G_DVR_mulGen_isGen_of_isGen
import Theorems.hex_b0.hex_c6.Thm_ReciprocityTheory_ChartRestriction_G_DVR_wchart_empty
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_ef.hex_91.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_gen
import Theorems.hex_41.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gm_res
import Theorems.hex_c1.hex_4c.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_unit_ext
import Theorems.hex_1e.hex_5c.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_inv
import Theorems.hex_84.hex_65.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_of
import Theorems.hex_41.hex_df.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_one
import Theorems.hex_3f.hex_8c.Thm_ReciprocityTheory_ChartRestriction_G_Pdiv_PullbackComparison_unit_ext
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


section
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.DVR
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.UT
noncomputable section
namespace GlobalTheory.UT.PullDescent
section General
variable {X Y Y₃ E B G P S₀ : Scheme.{0}} {K K' : Type} [Fintype K] [Fintype K'] {ε : K → ℤ}
private theorem prod_pow_mul_prod_pow_neg_swap_eq_one {U : Type} [CommGroup U] {A B : Type} [Fintype A] [Fintype B]
    (F : B → A → U) (e : A → ℤ) (d : B → ℤ) :
    (∏ p : B × A, F p.1 p.2 ^ (e p.2 * d p.1)) * ∏ q : A × B, F q.2 q.1 ^ (-(d q.2 * e q.1)) = 1 := by
  rw [Fintype.prod_equiv (Equiv.prodComm A B) (fun q : A × B => F q.2 q.1 ^ (-(d q.2 * e q.1)))
      (fun p : B × A => F p.1 p.2 ^ (-(d p.1 * e p.2))) (fun _ => rfl),
    ← Finset.prod_mul_distrib]
  exact Finset.prod_eq_one fun p _ => by rw [mul_comm (d p.1), zpow_neg, mul_inv_cancel]
end General
end GlobalTheory.UT.PullDescent
end
end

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
theorem _root_.solution {M : LB X} (hM : M.IsLB) {φ : K → (Y ⟶ X)} {θ : K' → (Y₃ ⟶ X)} {δ : K' → ℤ}
    (b : LB.Gen (LB.LinComb M φ ε)) (hb : b.IsGen) (c : LB.Gen (LB.LinComb M θ δ)) (hc : c.IsGen)
    (ψ : K' → (P ⟶ Y)) (χ : K → (P ⟶ Y₃)) (h : ∀ i k, ψ i ≫ φ k = χ k ≫ θ i)
    (p : P ⟶ S₀) (e : S₀ ⟶ P) (he : e ≫ p = 𝟙 _) (hp : Function.Surjective p.appTop.hom)
    (nb : ∀ i y J, Good M y J → val b (e ≫ ψ i) y J = 1) (nc : ∀ k y J, Good M y J → val c (e ≫ χ k) y J = 1)
    (Z : Scheme.{0}) (r : Z ⟶ P) (z : Z) (J) (hJ : Good M z J) :
    ∏ i, val b (r ≫ ψ i) z J ^ δ i = ∏ k, val c (r ≫ χ k) z J ^ ε k := by
  obtain ⟨U, hU, hUv⟩ := exists_prod b hb ψ δ
  obtain ⟨V, hV, hVv⟩ := exists_prod c hc χ ε
  have hW := mulGen_isGen_of_isGen _ hU _ (invGen_isGen_of_isGen _ hV)
  obtain ⟨q, -, hq⟩ := exists_gen hM (φ' := (PEmpty.elim : PEmpty → (P ⟶ X))) (ε' := PEmpty.elim) (by
      intro U _ f
      simp only [Fintype.prod_sum_type, Sum.elim_inl, Sum.elim_inr, ← h, Finset.univ_eq_empty,
        Finset.prod_empty]
      exact prod_pow_mul_prod_pow_neg_swap_eq_one (fun i k => f (ψ i ≫ φ k)) ε δ) _ hW
  obtain ⟨ρ, hρ⟩ : ∃ ρ : Γ(P, ⊤)ˣ, ∀ (Z : Scheme.{0}) (r : Z ⟶ P) (z : Z) (J), Good M z J →
      val U r z J * (val V r z J)⁻¹ = gm r z ⊤ ρ := by
    refine ⟨res (ReciprocityTheory.ChartRestriction.G.DVR.wchart_empty (L := M) (Y := P) PEmpty.elim).ge (q.s PEmpty.elim),
      fun Z r z J hJ => ?_⟩
    have e₁ := hq Z r z J hJ
    rw [val_mul hJ, val_inv] at e₁
    rw [← e₁, val_of q r z J PEmpty.elim (fun k => k.elim)]
    exact (gm_res r z _ (by simp) _).symm

  have h0 : ∀ y : S₀, gm e y ⊤ ρ = 1 := by
    intro y
    obtain ⟨J', hJ'⟩ := GlobalTheory.UU.exists_good_pt hM y
    rw [← hρ S₀ e y J' hJ', hUv S₀ e y J' hJ', hVv S₀ e y J' hJ']
    simp [nb _ y J' hJ', nc _ y J' hJ']
  have h1 : Units.map e.appTop.hom.toMonoidHom ρ = 1 := by
    apply unit_ext (V := ⊤)
    intro x _
    rw [← GlobalTheory.UU.gm_top, h0 x, map_one]
  obtain ⟨a, ha⟩ := hp ρ.val
  have h2 : e.appTop.hom ρ.val = 1 := by simpa using congrArg Units.val h1
  have h3 : e.appTop.hom (p.appTop.hom a) = a := by
    have h3' := congrArg (fun g : S₀ ⟶ S₀ => g.appTop.hom a) he
    simp at h3'
    exact h3'
  have h4 : ρ = 1 := by
    ext
    rw [← ha, ← h3, ha, h2, map_one, Units.val_one]
  have h5 := hρ Z r z J hJ
  rw [h4, map_one, hUv Z r z J hJ, hVv Z r z J hJ] at h5
  exact mul_inv_eq_one.mp h5
end GlobalTheory.UT.PullDescent
