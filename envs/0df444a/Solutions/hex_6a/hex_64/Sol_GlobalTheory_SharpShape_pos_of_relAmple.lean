-- Prove2me | solution 1 for GlobalTheory.SharpShape.pos_of_relAmple
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T23:00:05.595045+00:00
-- url     : https://prove2.me/submissions/78dc4600-7dc2-44fe-aabf-3edd98368671

import Mathlib
import Definitions.hex_bc.hex_1b.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_IsGaloisCover
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_e0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsHolPeriods
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_2c.hex_05.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_BiadditiveOfTrivAxesStatement
import Definitions.hex_eb.hex_61.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_LineBundleIsoLinCombSymmBiadditiveSubstitutionStatement
import Definitions.hex_38.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_RelAmpleFormBundlePowerOfPosDefStatement
import Definitions.hex_d4.hex_79.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ClsLinCombSingle
import Definitions.hex_ef.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_IsProjOverIffIsProperAndExistsIsAmpleLB
import Definitions.hex_94.hex_55.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_EqOfIsMinInClassTwoOfSameClassFour
import Definitions.hex_a0.hex_20.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_IsIsoIffBijectiveOverAlgClosed
import Definitions.hex_ea.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_EighthPowerShapeDependsOnlyOnMatrices
import Theorems.hex_3b.hex_0d.Thm_GlobalTheory_SharpShape_exists_affine_of_nonpos
import Theorems.hex_d6.hex_40.Thm_GlobalTheory_SharpShape_eq_comp_of_affine
import Theorems.hex_9e.hex_fa.Thm_GlobalTheory_SharpShape_exists_lift_over
import Theorems.hex_b4.hex_7b.Thm_GlobalTheory_SharpShape_not_killed
import Theorems.hex_85.hex_36.Thm_GlobalTheory_SharpShape_bilin
import Theorems.hex_51.hex_44.Thm_GlobalTheory_AbLaw_CechOne_IsCocycle_diag
import Theorems.hex_71.hex_b8.Thm_GlobalTheory_AbLaw_CechOne_kerEquiv_val
import Theorems.hex_1f.hex_29.Thm_GlobalTheory_AbLaw_SecOnR_baseChangeEquiv_tmul
import Theorems.hex_90.hex_7a.Thm_GlobalTheory_AbLaw_cechLBBaseChangeIso_hom
import Theorems.hex_74.hex_c7.Thm_GlobalTheory_Cartier_SecMaps_unique
import Theorems.hex_a1.hex_97.Thm_GlobalTheory_CechPic_cls_pull
import Theorems.hex_69.hex_74.Thm_GlobalTheory_CechPic_pull_comp
import Theorems.hex_5e.hex_69.Thm_GlobalTheory_Descent_freeIso_hom
import Theorems.hex_92.hex_1e.Thm_GlobalTheory_FinEt_exists_algClosed_point
import Theorems.hex_64.hex_27.Thm_GlobalTheory_GrSum_map_of
import Theorems.hex_29.hex_46.Thm_GlobalTheory_IsHilbertPoly_unique
import Theorems.hex_ec.hex_67.Thm_GlobalTheory_IsSiegel_mk
import Theorems.hex_f8.hex_c6.Thm_GlobalTheory_KuennethOne_appLE_rs
import Theorems.hex_1e.hex_6f.Thm_GlobalTheory_KuennethOne_rs_appLE
import Theorems.hex_58.hex_09.Thm_GlobalTheory_KuennethOne_rs_rs
import Theorems.hex_d5.hex_c5.Thm_GlobalTheory_KuennethOne_rs_self
import Theorems.hex_a6.hex_ec.Thm_GlobalTheory_LB_pullbackIso_hom
import Theorems.hex_d7.hex_e1.Thm_GlobalTheory_ProjSpace_gradedMap_apply
import Theorems.hex_a0.hex_d7.Thm_GlobalTheory_QCoh_Qcqs_appLinearBase_apply
import Theorems.hex_f3.hex_c6.Thm_GlobalTheory_QCoh_germLinear_apply
import Theorems.hex_45.hex_23.Thm_GlobalTheory_QCoh_homAppLinear_apply
import Theorems.hex_7d.hex_4e.Thm_GlobalTheory_QCoh_resBasicOpen_apply
import Theorems.hex_1b.hex_0a.Thm_GlobalTheory_QCoh_resLinear_apply
import Theorems.hex_1a.hex_63.Thm_GlobalTheory_Wick_dividedContraction_one
import Theorems.hex_da.hex_d6.Thm_GlobalTheory_isAmpleLB_of_relAmple
import Theorems.hex_8e.hex_d0.Thm_GlobalTheory_locCubeMap_app_toLocCube
import Theorems.hex_86.hex_4e.Thm_GlobalTheory_locCubeMap_id
import Theorems.hex_6c.hex_2a.Thm_GlobalTheory_powFn_powSecMk
import Theorems.hex_ae.hex_7f.Thm_GlobalTheory_powFn_secCast
import Theorems.hex_e8.hex_e6.Thm_GlobalTheory_powFn_secMul
import Theorems.hex_af.hex_71.Thm_GlobalTheory_powFn_secOfFn
import Theorems.hex_d2.hex_d2.Thm_GlobalTheory_powFn_secPow
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_9f.hex_68.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_pull_isLB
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
attribute [local simp] GlobalTheory.KuennethOne.appLE_rs
attribute [local simp] GlobalTheory.KuennethOne.rs_appLE
attribute [local simp] GlobalTheory.KuennethOne.rs_rs
attribute [local simp] GlobalTheory.KuennethOne.rs_self
attribute [local simp] GlobalTheory.LB.pullbackIso_hom
attribute [local simp] GlobalTheory.ProjSpace.gradedMap_apply
attribute [local simp] GlobalTheory.QCoh.Qcqs.appLinearBase_apply
attribute [local simp] GlobalTheory.QCoh.germLinear_apply
attribute [local simp] GlobalTheory.QCoh.homAppLinear_apply
attribute [local simp] GlobalTheory.QCoh.resBasicOpen_apply
attribute [local simp] GlobalTheory.QCoh.resLinear_apply
attribute [local simp] GlobalTheory.Wick.dividedContraction_one
attribute [local simp] GlobalTheory.locCubeMap_app_toLocCube
attribute [local simp] GlobalTheory.locCubeMap_id
attribute [local simp] GlobalTheory.powFn_powSecMk
attribute [local simp] GlobalTheory.powFn_secCast
attribute [local simp] GlobalTheory.powFn_secMul
attribute [local simp] GlobalTheory.powFn_secOfFn
attribute [local simp] GlobalTheory.powFn_secPow



set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj TensorProduct
open GlobalTheory.ZM
noncomputable section
open GlobalTheory GlobalTheory.SharpShape
open GlobalTheory.CechPic GlobalTheory.ClassMin
variable {h k : ℕ} {B : Type} [CommRing B] {ζ : B} {S : Scheme.{0}} {s : S ⟶ Sp B}
namespace GlobalTheory.SharpShape
theorem _root_.solution (hL : Out.Laws) (c : SiegPre h k ζ s) (hc : Out.RelAmple c.A c.diag) (P : Out.PolAV S)
    (hg : 1 ≤ P.g) (p : S) {n : ℕ} (pr : Fin n → (P.A ⟶ c.A)) (hpr : ∀ u, IsMonHom (pr u))
    (hprod : ∀ (T : Over S) (y : Fin n → (T ⟶ c.A)), ∃! x : T ⟶ P.A, ∀ u, x ≫ pr u = y u)
    (W : Matrix (Fin n) (Fin n) ℤ) (M : LB P.A.left) (hM : M.IsLB) (hA : Out.RelAmple P.A M)
    (e : cls M hM = ∑ uv : Fin n × Fin n, W uv.1 uv.2 • pull (lift (pr uv.1) (pr uv.2)).left (cls c.P c.isLB))
    (u : Fin n → ℤ) (hu : u ≠ 0) : 0 < dotProduct u (W.mulVec u) := by
  by_contra hneg
  obtain ⟨m, hm⟩ : ∃ m : ℕ, dotProduct u (W.mulVec u) = -(m : ℤ) := ⟨(dotProduct u (W.mulVec u)).natAbs, by omega⟩
  obtain ⟨w, hw⟩ := Function.ne_iff.1 hu
  obtain ⟨K, _, _, x, -⟩ := FinEt.exists_algClosed_point S p
  obtain ⟨P', φ, hφ, hg', hmul, -⟩ := hL.polBaseChange S (Sp K) x P
  obtain ⟨U, hU, hp, -⟩ := exists_isAffineOpen_mem_and_subset (X := S) (U := ⊤) (x := x (default : PrimeSpectrum K)) trivial
  have : Subsingleton (Sp K) := inferInstanceAs (Subsingleton (PrimeSpectrum K))
  have hxU : ∀ y, x y ∈ U := fun y => by rwa [Subsingleton.elim y (default : PrimeSpectrum K)]
  let ρ : ∀ T : Over (Sp K), (T ⟶ P'.A) →* (Over.mk (T.hom ≫ x) ⟶ P.A) := fun T =>
    MonoidHom.mk' (Out.toBase hφ.w) (hmul T)
  have inj : ∀ {T : Over (Sp K)} {a b : T ⟶ P'.A}, ρ T a = ρ T b → a = b := fun {T a b} e =>
    Over.OverMorphism.ext (hφ.hom_ext (congrArg (fun q => q.left) e) (by rw [Over.w, Over.w]))
  let T : Over S := Over.mk (P'.A.hom ≫ x)
  let gp : T ⟶ P.A := ρ P'.A (𝟙 _)
  let z : Over.mk (𝟙 (Sp K)) ⟶ P'.A := 1
  have hz : z.left ≫ P'.A.hom = 𝟙 _ := Over.w z
  let T₀ : Over S := Over.mk (𝟙 (Sp K) ≫ x)
  let z₀ : T₀ ⟶ T := Over.homMk z.left (by
    show z.left ≫ P'.A.hom ≫ x = 𝟙 _ ≫ x
    rw [← Category.assoc, hz]
    rfl)
  let π₀ : T ⟶ T₀ := Over.homMk P'.A.hom (by
    show P'.A.hom ≫ 𝟙 _ ≫ x = P'.A.hom ≫ x
    rw [Category.id_comp])
  have hz₀ : z₀ ≫ gp = 1 := by
    refine Eq.trans (Over.OverMorphism.ext ?_) (map_one (ρ (Over.mk (𝟙 (Sp K)))))
    show z.left ≫ 𝟙 _ ≫ φ = z.left ≫ φ
    rw [Category.id_comp]
  have hbij := hL.globalFns (Sp K) P'.A P'.isAb
  have hF : IsField Γ(P'.A.left, ⊤) :=
    ((Scheme.ΓSpecIso (CommRingCat.of K)).symm.commRingCatIsoToRingEquiv.trans
      (RingEquiv.ofBijective _ hbij)).symm.toMulEquiv.isField (Field.toIsField K)
  have hTU : ∀ y, T.hom y ∈ U := fun y => hxU (P'.A.hom y)
  have key : ∀ v, (gp ≫ pr v) ^ u w = 1 := fun v => by
    obtain ⟨f, hf, -⟩ := hprod T fun i => (gp ≫ pr v) ^ u i
    obtain ⟨f', hf'⟩ := exists_lift_over f U hTU
    obtain ⟨a', ha'⟩ := exists_lift_over (gp ≫ pr v) U hTU
    have hD : c.diag.IsLB := pull_isLB c.isLB _
    have b := bilin hL.globalFns c hc T (fun _ : Fin 1 => gp ≫ pr v) W (Matrix.of fun _ _ => -(m : ℤ))
      (Matrix.of fun i _ => u i) (by
      ext i j
      simp only [Matrix.add_apply, Matrix.transpose_apply, Matrix.mul_apply, Matrix.of_apply, ← hm, dotProduct, Matrix.mulVec,
        Finset.mul_sum, Finset.sum_mul, mul_add, add_mul, Finset.sum_add_distrib]
      congr 1
      · rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
      · exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring)
    simp only [Matrix.of_apply, Fin.prod_univ_one, Finset.sum_const, Finset.card_univ, Fintype.card_prod,
      Fintype.card_fin, Nat.mul_one, one_smul] at b
    obtain ⟨V, hV, hfV⟩ := exists_affine_of_nonpos hF (z.left (default : PrimeSpectrum K)) f' a'
      (isAmpleLB_of_relAmple P.A hM hA U hU) (isAmpleLB_of_relAmple c.A hD hc U hU) m (by
        rw [cls_pull hM, cls_pull hD, ← pull_comp, ← pull_comp, hf', ha', e, map_sum]
        have e₁ : ∀ uv : Fin n × Fin n, pull f.left (W uv.1 uv.2 • pull (lift (pr uv.1) (pr uv.2)).left (cls c.P c.isLB)) =
            W uv.1 uv.2 • pull (lift ((gp ≫ pr v) ^ u uv.1) ((gp ≫ pr v) ^ u uv.2)).left
              (cls c.P c.isLB) := fun uv => by
          rw [map_zsmul, ← pull_comp, ← Over.comp_left, comp_lift, hf, hf]
        have e₂ : pull (gp ≫ pr v).left (cls c.diag hD) = pull (lift (gp ≫ pr v) (gp ≫ pr v)).left (cls c.P c.isLB) := by
          refine (pull_comp _ _ (cls c.P c.isLB)).symm.trans ?_
          rw [← Over.comp_left, comp_lift, Category.comp_id]
        rw [Finset.sum_congr rfl fun uv _ => e₁ uv, ← b, e₂, neg_smul, natCast_zsmul,
          neg_add_cancel])
    have e₃ := eq_comp_of_affine P'.A.hom z.left hz hbij f' V hV hfV
    have e₄ : f = π₀ ≫ z₀ ≫ f := Over.OverMorphism.ext (by
      show f.left = P'.A.hom ≫ z.left ≫ f.left
      rw [← hf']
      conv_lhs => rw [e₃]
      simp only [Category.assoc])
    have := hpr v
    have e₅ : z₀ ≫ (gp ≫ pr v) ^ u w = 1 := by
      refine (map_zpow (preHom (G := c.A) z₀) _ _).trans ?_
      have : preHom z₀ (gp ≫ pr v) = 1 := by
        show z₀ ≫ gp ≫ pr v = 1
        rw [← Category.assoc, hz₀]
        exact map_one (postHom (pr v) T₀)
      rw [this, one_zpow]
    rw [← hf w, e₄, Category.assoc, Category.assoc, hf w, e₅]
    exact map_one (preHom π₀)
  refine not_killed hL P' (hg'.symm ▸ hg) hw (inj ?_)
  rw [map_zpow, map_one]
  refine (hprod T fun _ => 1).unique (fun v => ?_) fun v => ?_
  · have := hpr v
    exact (map_zpow (postHom (pr v) T) gp _).trans (key v)
  · have := hpr v
    exact map_one (postHom (pr v) T)
end GlobalTheory.SharpShape
