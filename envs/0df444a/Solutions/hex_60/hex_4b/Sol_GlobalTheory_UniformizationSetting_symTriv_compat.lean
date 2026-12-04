-- Prove2me | solution 1 for GlobalTheory.UniformizationSetting.symTriv_compat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T13:12:38.952684+00:00
-- url     : https://prove2.me/submissions/e6c9c8b4-5de9-4a17-9087-702d44284b34

import Mathlib
import Definitions.hex_f5.hex_52.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_IsCPPullback
import Definitions.hex_1a.hex_a0.Def_Development_AbelianVarietyTheory_BlockTheory_CMModuli_AlgebraLevelSetting
import Definitions.hex_c8.hex_0f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsMonHomOfMul
import Definitions.hex_02.hex_42.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_EvenCubicUnitEqOne
import Definitions.hex_57.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_NonemptyMumfordTorusQuotientTower
import Definitions.hex_cb.hex_69.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_IsSemiAbelianAndTqOfIsGt
import Definitions.hex_f6.hex_57.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_MumfordTowerRepWtMulAdd
import Definitions.hex_35.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_LiftConnectedOfTrivialUnique
import Definitions.hex_bb.hex_48.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_IsSemiAbelianOfLevel
import Theorems.hex_1d.hex_5e.Thm_GlobalTheory_UniformizationSetting_cubV_congr
import Theorems.hex_fe.hex_83.Thm_GlobalTheory_CommutatorPairing_exists_ratio
import Theorems.hex_2a.hex_25.Thm_GlobalTheory_CubTrivTorus_eq_one_of_even
import Theorems.hex_b8.hex_4b.Thm_GlobalTheory_CubeLift_Reduces_even
import Theorems.hex_5e.hex_69.Thm_GlobalTheory_Descent_freeIso_hom
import Theorems.hex_05.hex_38.Thm_GlobalTheory_EquivDesc_exists_ratio
import Theorems.hex_d5.hex_bd.Thm_GlobalTheory_IsCoaction_injective
import Theorems.hex_82.hex_b0.Thm_GlobalTheory_IsoDesc_IsQuot_exists_ratio
import Theorems.hex_a6.hex_8d.Thm_GlobalTheory_IsoDesc_IsQuot_trans
import Theorems.hex_a6.hex_ec.Thm_GlobalTheory_LB_pullbackIso_hom
import Theorems.hex_f3.hex_c6.Thm_GlobalTheory_QCoh_germLinear_apply
import Theorems.hex_45.hex_23.Thm_GlobalTheory_QCoh_homAppLinear_apply
import Theorems.hex_7d.hex_4e.Thm_GlobalTheory_QCoh_resBasicOpen_apply
import Theorems.hex_1b.hex_0a.Thm_GlobalTheory_QCoh_resLinear_apply
import Theorems.hex_bd.hex_de.Thm_GlobalTheory_SplitTorus_isGrpPullback_bcMap
import Theorems.hex_da.hex_ba.Thm_GlobalTheory_SqZero_ptsMap_apply
import Theorems.hex_ba.hex_ef.Thm_GlobalTheory_TorusCoord_IsPointOf_pull
import Theorems.hex_a2.hex_06.Thm_GlobalTheory_UU_IsWt_pull
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_d6.hex_97.Thm_GlobalTheory_UU_TowerEx_toBase_mul
import Theorems.hex_29.hex_73.Thm_GlobalTheory_UU_mem_kSubgroup
import Theorems.hex_93.hex_1b.Thm_GlobalTheory_coe_unitsAddMonoidAlgebraEquiv
import Theorems.hex_7b.hex_50.Thm_GlobalTheory_mem_coactionWeightSpace
import Theorems.hex_90.hex_70.Thm_GlobalTheory_restrictPoints_val
import Theorems.hex_7b.hex_27.Thm_GlobalTheory_trivialCoaction_apply
import Theorems.hex_bc.hex_c4.Thm_GlobalTheory_tupleCoface_last
import Theorems.hex_9d.hex_a0.Thm_GlobalTheory_tupleCoface_zero
import Theorems.hex_43.hex_26.Thm_GlobalTheory_tupleContraction_apply
import Theorems.hex_8d.hex_f4.Thm_P2M_GlobalTheory_hochschildD__trivialCoaction_d0af9f793cf0
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_8b.hex_1d.Thm_P2M_GlobalTheory_pic_groupAlgebra_of_isIntegrallyClosed__4f9bdb8fe068
import Theorems.hex_e7.hex_49.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_gen
import Theorems.hex_e9.hex_7c.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_pull
import Theorems.hex_b1.hex_e6.Thm_ReciprocityTheory_ChartRestriction_G_DVR_pullGen_isGen
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_23.hex_8e.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_pull
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.Descent.freeIso_hom
attribute [local simp] GlobalTheory.LB.pullbackIso_hom
attribute [local simp] GlobalTheory.QCoh.germLinear_apply
attribute [local simp] GlobalTheory.QCoh.homAppLinear_apply
attribute [local simp] GlobalTheory.QCoh.resBasicOpen_apply
attribute [local simp] GlobalTheory.QCoh.resLinear_apply
attribute [local simp] GlobalTheory.SqZero.ptsMap_apply
attribute [local simp] GlobalTheory.UU.mem_kSubgroup
attribute [local simp] GlobalTheory.coe_unitsAddMonoidAlgebraEquiv
attribute [local simp] GlobalTheory.mem_coactionWeightSpace
attribute [local simp] GlobalTheory.restrictPoints_val
attribute [local simp] GlobalTheory.trivialCoaction_apply
attribute [local simp] GlobalTheory.tupleCoface_last
attribute [local simp] GlobalTheory.tupleCoface_zero
attribute [local simp] GlobalTheory.tupleContraction_apply
attribute [local simp] P2M_GlobalTheory_hochschildD__trivialCoaction_d0af9f793cf0



set_option autoImplicit false
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.UU
open GlobalTheory.IndefiniteRowSideFullHecke.AlgebraLevelSetting (SymTriv Level Step FormalTorus Lv pr torus_w)
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
noncomputable section
open GlobalTheory GlobalTheory.UniformizationSetting
variable {S S' : Scheme.{0}} {G : Over S} {G' H : Over S'} [GrpObj G] [IsCommMonObj G] [GrpObj G'] [IsCommMonObj G']
  [GrpObj H] {P : CP G} {P' : CP G'} {f : S' ⟶ S} {F : G'.left ⟶ G.left} {hw : F ≫ G.hom = G'.hom ≫ f}
  {w : LB.Iso P'.L.L (P.L.L.pull F)} {i : H ⟶ G'}
variable {S'' : Scheme.{0}} {X : Type} [AddCommGroup X]
namespace GlobalTheory.UniformizationSetting
theorem _root_.solution [ConnectedSpace S''] [Module.Free ℤ X] {g : S'' ⟶ S'} {f'' : S'' ⟶ S}
    {j : (splitTorus S' X).left ⟶ G.left} {hj : j ≫ G.hom = (splitTorus S' X).hom ≫ f}
    {j'' : (splitTorus S'' X).left ⟶ G.left} {hj'' : j'' ≫ G.hom = (splitTorus S'' X).hom ≫ f''}
    (σ : SymTriv P j hj) (σ'' : SymTriv P j'' hj'') (ef : g ≫ f = f'') (ej : SplitTorus.bcMap g X ≫ j = j'')
    (Z : Scheme.{0}) (r : Z ⟶ (splitTorus S'' X).left) (z : Z) (J) (hJ : Good P.L.L z J) :
    val σ.s (r ≫ SplitTorus.bcMap g X) z J = val σ''.s r z J := by
  subst ef ej
  have hE := SplitTorus.isGrpPullback_bcMap g X
  obtain ⟨a, ha⟩ := TorusCoord.exists_ratio P.L.isLB (fun U _ k => by
      simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
      rw [← Category.assoc, hE.1.w, Category.assoc, Category.assoc])
    (LB.pullGen P.L.L _ _ σ.s (SplitTorus.bcMap g X)) (DVR.pullGen_isGen _ _ _ _ σ.gen _) σ''.s σ''.gen
  have ha' : ∀ (Z : Scheme.{0}) (r : Z ⟶ (splitTorus S'' X).left) (z : Z) (J), Good P.L.L z J →
      val σ.s (r ≫ SplitTorus.bcMap g X) z J = gm r z ⊤ a * val σ''.s r z J := fun Z r z J hJ =>
    (val_pull hJ _ _ _).symm.trans (ha Z r z J hJ)
  let β := toBaseHom (TowerEx.toBase_mul hE hE.1.w)
  have h₃ : ∀ (Z : Over S'') (x y u : Z ⟶ splitTorus S'' X) (z : Z.left),
      gm (x * y * u).left z ⊤ a * gm x.left z ⊤ a * gm y.left z ⊤ a * gm u.left z ⊤ a =
        gm (x * y).left z ⊤ a * gm (x * u).left z ⊤ a * gm (y * u).left z ⊤ a := fun Z x y u z => by
    obtain ⟨J, hJ⟩ := exists_good_pt P.L.isLB z
    obtain ⟨V, hV⟩ : ∃ V : (Z ⟶ splitTorus S'' X) → (Z.left.presheaf.stalk z)ˣ,
      ∀ t, V t = val σ.s (β Z t).left z J := ⟨_, fun _ => rfl⟩
    have b := σ.cub _ (β Z x) (β Z y) (β Z u) z J hJ
    simp only [← map_mul] at b
    have c := σ''.cub Z x y u z J hJ
    obtain ⟨C, hC⟩ : ∃ C, C = @id (Z.left.presheaf.stalk z)ˣ (cubV P.c (T := Over.mk (Z.hom ≫ g ≫ f)) z J
      (toBase hj'' x) (toBase hj'' y) (toBase hj'' u)) := ⟨_, rfl⟩
    have b' : V (x * y * u) * V x * V y * V u = C * V (x * y) * V (x * u) * V (y * u) := by
      rw [hC, cubV_congr P.c z J (x' := toBase hj (β Z x)) (y' := toBase hj (β Z y)) (u' := toBase hj (β Z u))
        (Category.assoc _ _ _).symm (Category.assoc _ _ _).symm (Category.assoc _ _ _).symm]
      simp only [hV]; exact b
    have v : ∀ t, V t = gm t.left z ⊤ a * val σ''.s t.left z J := fun t => (hV t).trans (ha' _ t.left z J hJ)
    rw [← hC] at c
    simp only [v] at b'
    apply Additive.ofMul.injective
    have c' := congrArg Additive.ofMul c
    have b'' := congrArg Additive.ofMul b'
    simp only [ofMul_mul] at c' b'' ⊢
    linear_combination (norm := abel) b'' - c'
  have a1 : a = 1 := CubTrivTorus.eq_one_of_even a h₃ (fun Z z => by
      have := h₃ Z 1 1 1 z
      simp only [_root_.mul_one] at this
      exact mul_eq_left.1 this) fun Z x z => by
    obtain ⟨J, hJ⟩ := exists_good_pt P.L.isLB z
    have b := σ.even _ (β Z x) z J hJ
    rw [← map_inv] at b
    have b' : val σ.s ((x⁻¹).left ≫ SplitTorus.bcMap g X) z J =
      val P.sym ((x.left ≫ SplitTorus.bcMap g X) ≫ j) z J * val σ.s (x.left ≫ SplitTorus.bcMap g X) z J := b
    rw [ha' _ _ z J hJ, ha' _ _ z J hJ, σ''.even Z x z J hJ, Category.assoc x.left,
      mul_left_comm _ (gm x.left z ⊤ a)] at b'
    exact mul_right_cancel b'
  rw [ha' Z r z J hJ, a1, map_one, _root_.one_mul]
end GlobalTheory.UniformizationSetting
