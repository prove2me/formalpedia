-- Prove2me | solution 1 for GlobalTheory.UU.BiLift.exists_lift
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T09:44:15.712566+00:00
-- url     : https://prove2.me/submissions/09bb03b0-3178-4bfc-903a-8f1ada203fd6

import Mathlib
import Definitions.hex_6e.hex_57.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_CubeVal
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_81.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_IsNsmul
import Definitions.hex_96.hex_31.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_QkToAkU
import Definitions.hex_4f.hex_f8.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_PointEqOfSubsingleton
import Definitions.hex_7f.hex_8d.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_ExistsUniqueTorusCompat
import Definitions.hex_2c.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsPullLam
import Definitions.hex_66.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_EqOneOfGroupLike
import Definitions.hex_34.hex_28.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_BiTrivTransport
import Definitions.hex_06.hex_71.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_CoeffMemOfPoints
import Definitions.hex_ea.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_BiTrivLiftOfIsNilpotent
import Theorems.hex_62.hex_32.Thm_GlobalTheory_UU_BiLift_exists_opn_lift
import Theorems.hex_73.hex_16.Thm_P2M_GlobalTheory_UU_BiLift_unit_eq_one__d575163e015c
import Theorems.hex_21.hex_45.Thm_GlobalTheory_UU_BiLift_exists_affine_mem
import Theorems.hex_c6.hex_0b.Thm_GlobalTheory_UU_BiLift_exists_glued
import Theorems.hex_5e.hex_69.Thm_GlobalTheory_Descent_freeIso_hom
import Theorems.hex_aa.hex_01.Thm_GlobalTheory_FunDescent_hom_ext
import Theorems.hex_f3.hex_c6.Thm_GlobalTheory_QCoh_germLinear_apply
import Theorems.hex_7d.hex_4e.Thm_GlobalTheory_QCoh_resBasicOpen_apply
import Theorems.hex_1b.hex_0a.Thm_GlobalTheory_QCoh_resLinear_apply
import Theorems.hex_b1.hex_0b.Thm_GlobalTheory_UU_BiLift_exists_defect
import Theorems.hex_bf.hex_81.Thm_GlobalTheory_UU_BiLift_exists_pull_lam
import Theorems.hex_3a.hex_f9.Thm_GlobalTheory_UU_BiLift_formEq_refl
import Theorems.hex_cf.hex_56.Thm_GlobalTheory_UU_BiLift_prod_lam
import Theorems.hex_3e.hex_39.Thm_GlobalTheory_UU_BiTransport_lift_lam
import Theorems.hex_94.hex_a9.Thm_GlobalTheory_UU_BiTransport_prod_lam
import Theorems.hex_93.hex_1b.Thm_GlobalTheory_coe_unitsAddMonoidAlgebraEquiv
import Theorems.hex_7b.hex_50.Thm_GlobalTheory_mem_coactionWeightSpace
import Theorems.hex_7b.hex_27.Thm_GlobalTheory_trivialCoaction_apply
import Theorems.hex_bc.hex_c4.Thm_GlobalTheory_tupleCoface_last
import Theorems.hex_9d.hex_a0.Thm_GlobalTheory_tupleCoface_zero
import Theorems.hex_43.hex_26.Thm_GlobalTheory_tupleContraction_apply
import Theorems.hex_67.hex_a3.Thm_P2M_GlobalTheory_UU_BiLift_exists_defect__90f18aed83a4
import Theorems.hex_8d.hex_f4.Thm_P2M_GlobalTheory_hochschildD__trivialCoaction_d0af9f793cf0
import Theorems.hex_0d.hex_27.Thm_P2M_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsCub_face__8d4277abb339
import Theorems.hex_ac.hex_9c.Thm_ReciprocityTheory_ChartRestriction_G_DVR_invGen_isGen
import Theorems.hex_e6.hex_80.Thm_ReciprocityTheory_ChartRestriction_G_DVR_mulGen_isGen
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_ef.hex_91.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_gen
import Theorems.hex_0f.hex_3c.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_isCub_cubV
import Theorems.hex_1e.hex_5c.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_inv
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.Descent.freeIso_hom
attribute [local simp] GlobalTheory.QCoh.germLinear_apply
attribute [local simp] GlobalTheory.QCoh.resBasicOpen_apply
attribute [local simp] GlobalTheory.QCoh.resLinear_apply
attribute [local simp] GlobalTheory.coe_unitsAddMonoidAlgebraEquiv
attribute [local simp] GlobalTheory.mem_coactionWeightSpace
attribute [local simp] GlobalTheory.trivialCoaction_apply
attribute [local simp] GlobalTheory.tupleCoface_last
attribute [local simp] GlobalTheory.tupleCoface_zero
attribute [local simp] GlobalTheory.tupleContraction_apply
attribute [local simp] P2M_GlobalTheory_hochschildD__trivialCoaction_d0af9f793cf0


section
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.UU
noncomputable section
namespace GlobalTheory.UU.BiLift
variable {A : Type} [CommRing A] {J : Ideal A} {X : Type} [AddCommGroup X]
  {G : Over (Spec (CommRingCat.of A))} [GrpObj G] [IsCommMonObj G] {L : RigLB G}
set_option hygiene false in
local notation "𝕋" => splitTorus (Spec (CommRingCat.of A)) X
private theorem exists_unit_ratio_of_isGen (c : CubicalStr G L) {W : Over (Spec (CommRingCat.of A))} (a x : W ⟶ G)
    (σ₁ σ₂ : LB.Gen (LB.LinComb L.L (lam a x) Oε)) (h₁ : σ₁.IsGen) (h₂ : σ₂.IsGen) :
    ∃ f : Γ(W.left, ⊤)ˣ, ∀ (Z : Over (Spec (CommRingCat.of A))) (r : Z ⟶ W) (z : Z.left) (I), Good L.L z I →
      val σ₁ r.left z I = gm r.left z ⊤ f * val σ₂ r.left z I := by
  have hL : L.L.IsLB := L.3
  have hF : FormEq (Sum.elim (lam a x) (lam a x)) (Sum.elim Oε fun k => -Oε k) (lam (1 : W ⟶ G) x) Oε := by
    intro U _ h
    rw [Fintype.prod_sum_type, prod_lam (1 : W ⟶ G) x h]
    simp only [Sum.elim_inl, Sum.elim_inr, zpow_neg, Finset.prod_inv_distrib, _root_.mul_inv_cancel, _root_.one_mul]
    rw [mul_right_comm (h _) (h _)⁻¹ (h _)⁻¹, _root_.mul_inv_cancel, _root_.one_mul, _root_.inv_mul_cancel]
  obtain ⟨s₃, g₃, v₃⟩ := exists_gen hL hF (LB.mulGen L.L _ _ _ _ σ₂ (LB.invGen L.L _ _ σ₂))
    (ReciprocityTheory.ChartRestriction.G.DVR.mulGen_isGen L.L _ _ _ _ _ _ h₂ (ReciprocityTheory.ChartRestriction.G.DVR.invGen_isGen L.L _ _ _ h₂))
  obtain ⟨f, hf⟩ := exists_defect c a 1 x (φ₁ := lam a x) (φ₂ := lam a x) (φ₃ := lam 1 x)
    (by rw [_root_.mul_one]; exact formEq_refl _) (formEq_refl _) (formEq_refl _) σ₁ σ₂ s₃ h₁ h₂ g₃
  refine ⟨f, fun Z r z I hI => ?_⟩
  rw [hf Z r z I hI, v₃ _ _ z I hI, val_mul hI, val_inv, _root_.mul_inv_cancel, _root_.mul_one]
  have e1 : r ≫ (1 : W ⟶ G) = 1 := by simp
  rw [e1, (isCub_cubV c hI).face₂, _root_.one_mul]
variable (c : CubicalStr G L) (i : 𝕋 ⟶ G)
  (s₀ : LB.Gen (LB.LinComb L.L (fun k => pullback.fst (𝕋 ⊗ G).hom (red J) ≫ lamφ i k) Oε))
variable {c i s₀}
variable (h₀ : s₀.IsGen)
  (l₀ : ∀ (Z : Over (Spec (CommRingCat.of A))) (t t' : Z ⟶ 𝕋) (x : Z ⟶ G)
    (a b d : Z.left ⟶ pullback (𝕋 ⊗ G).hom (red J)), a ≫ pullback.fst _ _ = (lift (t * t') x).left →
    b ≫ pullback.fst _ _ = (lift t x).left → d ≫ pullback.fst _ _ = (lift t' x).left → ∀ (z : Z.left) (I),
    Good L.L z I → val s₀ a z I = cubV c z I (t ≫ i) (t' ≫ i) x * val s₀ b z I * val s₀ d z I)
end GlobalTheory.UU.BiLift
namespace GlobalTheory.UU
end GlobalTheory.UU
end
end

set_option autoImplicit false
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.UU
noncomputable section
open GlobalTheory GlobalTheory.UU GlobalTheory.UU.BiLift
variable {A : Type} [CommRing A] {J : Ideal A} {X : Type} [AddCommGroup X]
  {G : Over (Spec (CommRingCat.of A))} [GrpObj G] [IsCommMonObj G] {L : RigLB G}
set_option hygiene false in
local notation "𝕋" => splitTorus (Spec (CommRingCat.of A)) X
variable (c : CubicalStr G L) (i : 𝕋 ⟶ G)
  (s₀ : LB.Gen (LB.LinComb L.L (fun k => pullback.fst (𝕋 ⊗ G).hom (red J) ≫ lamφ i k) Oε))
variable {c i s₀}
variable (h₀ : s₀.IsGen)
  (l₀ : ∀ (Z : Over (Spec (CommRingCat.of A))) (t t' : Z ⟶ 𝕋) (x : Z ⟶ G)
    (a b d : Z.left ⟶ pullback (𝕋 ⊗ G).hom (red J)), a ≫ pullback.fst _ _ = (lift (t * t') x).left →
    b ≫ pullback.fst _ _ = (lift t x).left → d ≫ pullback.fst _ _ = (lift t' x).left → ∀ (z : Z.left) (I),
    Good L.L z I → val s₀ a z I = cubV c z I (t ≫ i) (t' ≫ i) x * val s₀ b z I * val s₀ d z I)
include h₀ l₀
namespace GlobalTheory.UU.BiLift
theorem _root_.solution [IsMonHom i] (hJ : IsNilpotent J) :
    ∃ s : LB.Gen (LB.LinComb L.L (lamφ i) Oε), s.IsGen ∧
      (∀ (Z : Over (Spec (CommRingCat.of A))) (t : Z ⟶ 𝕋) (x : Z ⟶ G) (a : Z.left ⟶ pullback (𝕋 ⊗ G).hom (red J)),
        a ≫ pullback.fst _ _ = (lift t x).left → ∀ (z : Z.left) (I), Good L.L z I →
        val s (lift t x).left z I = val s₀ a z I) ∧
      ∀ (Z : Over (Spec (CommRingCat.of A))) (t t' : Z ⟶ 𝕋) (x : Z ⟶ G) (z : Z.left) (I), Good L.L z I →
        val s (lift (t * t') x).left z I =
          cubV c z I (t ≫ i) (t' ≫ i) x * val s (lift t x).left z I * val s (lift t' x).left z I := by
  have hL : L.L.IsLB := L.3
  obtain ⟨s, hs, hloc⟩ := exists_glued h₀ l₀ hJ
  choose s' rs' ls' agr using hloc
  obtain ⟨s₁, g₁, v₁⟩ := exists_gen hL (φ' := lam (fst 𝕋 G ≫ i) (snd 𝕋 G ≫ 𝟙 G)) (ε' := Oε)
    (fun U _ q => by simp only [Category.comp_id]; rfl) s hs
  obtain ⟨f, hf⟩ := exists_defect₁ c s₁ g₁
  have hmi : ∀ {Z : Over (Spec (CommRingCat.of A))} (u v : Z ⟶ 𝕋), (u * v) ≫ i = (u ≫ i) * (v ≫ i) :=
    fun u v => MonObj.mul_comp u v i
  have thru : ∀ {Z : Over (Spec (CommRingCat.of A))} (t : Z ⟶ 𝕋) (g : Z ⟶ G) (U : G.left.affineOpens)
      (y : Z ⟶ opn G U.1), y ≫ opnι G U.1 = g → ∀ (z : Z.left) (I), Good L.L z I →
        val s (lift t g).left z I = val (s' U) (lift t y).left z I := by
    intro Z t g U y hy z I hI
    rw [← hy]; exact agr U Z t y z I hI
  have hf1 : f = 1 := by
    refine unit_eq_one' fun p => ?_
    let π₃ : 𝕋 ⊗ 𝕋 ⊗ G ⟶ G := snd 𝕋 (𝕋 ⊗ G) ≫ snd 𝕋 G
    obtain ⟨U, hU⟩ := exists_affine_mem (π₃.left p)
    refine ⟨π₃.left ⁻¹ᵁ U.1, hU, fun z => ?_⟩
    let r := opnι (𝕋 ⊗ 𝕋 ⊗ G) (π₃.left ⁻¹ᵁ U.1)
    obtain ⟨y, hy⟩ := exists_opn_lift (r ≫ π₃) U.1 fun q => q.2
    obtain ⟨I, hI⟩ := exists_good_pt hL z
    let t := r ≫ fst 𝕋 (𝕋 ⊗ G)
    let t' := r ≫ snd 𝕋 (𝕋 ⊗ G) ≫ fst 𝕋 G
    have hr : lift t (lift t' (r ≫ π₃)) = r := by
      apply CartesianMonoidalCategory.hom_ext
      · rw [lift_fst]
      · apply CartesianMonoidalCategory.hom_ext
        · rw [lift_snd, lift_fst, Category.assoc]
        · rw [lift_snd, lift_snd, Category.assoc]
    have E := hf _ t t' (r ≫ π₃) z I hI
    rw [v₁ _ _ z I hI, v₁ _ _ z I hI, v₁ _ _ z I hI, Category.comp_id,
      thru (t * t') _ U y hy z I hI, thru t _ U y hy z I hI, thru t' _ U y hy z I hI,
      ls' U _ t t' y z I hI, hy] at E
    show gm r.left z ⊤ f = 1
    rw [← hr]
    exact mul_eq_right.mp E.symm
  let Po : Over (Spec (CommRingCat.of A)) := Over.mk (pullback.snd (𝕋 ⊗ G).hom (red J) ≫ red J)
  let π : Po ⟶ 𝕋 ⊗ G := Over.homMk (pullback.fst (𝕋 ⊗ G).hom (red J)) pullback.condition
  obtain ⟨σa, gσa, vσa⟩ := exists_pull_lam π (a' := (π ≫ fst 𝕋 G) ≫ i) (x' := π ≫ snd 𝕋 G)
    (Category.assoc _ _ _).symm (by rw [Category.comp_id]) s₁ g₁
  have hk : ∀ k, pullback.fst (𝕋 ⊗ G).hom (red J) ≫ lamφ i k = lam ((π ≫ fst 𝕋 G) ≫ i) (π ≫ snd 𝕋 G) k := by
    intro k
    change π.left ≫ lamφ i k = _
    have e' : π.left ≫ lamφ i k = (lift (π ≫ fst 𝕋 G) (π ≫ snd 𝕋 G)).left ≫ lamφ i k := by
      rw [lift_comp_fst_snd]
    rw [e', BiTransport.lift_lam]
    fin_cases k <;> rfl
  obtain ⟨σb, gσb, vσb⟩ := exists_gen hL (φ' := lam ((π ≫ fst 𝕋 G) ≫ i) (π ≫ snd 𝕋 G)) (ε' := Oε)
    (fun U _ q => Finset.prod_congr rfl fun k _ => by simp only [hk]) s₀ h₀
  obtain ⟨f₀, hf₀⟩ := exists_unit_ratio_of_isGen c ((π ≫ fst 𝕋 G) ≫ i) (π ≫ snd 𝕋 G) σa σb gσa gσb
  have hf₀1 : f₀ = 1 := by
    refine unit_eq_one' fun p => ?_
    obtain ⟨U, hU⟩ := exists_affine_mem ((π ≫ snd 𝕋 G).left p)
    refine ⟨(π ≫ snd 𝕋 G).left ⁻¹ᵁ U.1, hU, fun z => ?_⟩
    let r := opnι Po ((π ≫ snd 𝕋 G).left ⁻¹ᵁ U.1)
    obtain ⟨y, hy⟩ := exists_opn_lift (r ≫ π ≫ snd 𝕋 G) U.1 fun q => q.2
    obtain ⟨I, hI⟩ := exists_good_pt hL z
    have E := hf₀ _ r z I hI
    have e1 : r.left ≫ π.left = (lift (r ≫ π ≫ fst 𝕋 G) (y ≫ opnι G U.1)).left := by
      rw [hy, ← Over.comp_left, ← comp_lift, lift_comp_fst_snd]
    rw [vσa _ _ z I hI, vσb _ _ z I hI, v₁ _ _ z I hI, e1, agr U _ _ y z I hI,
      rs' U _ (r ≫ π ≫ fst 𝕋 G) y r.left e1 z I hI] at E
    exact mul_eq_right.mp E.symm
  refine ⟨s, hs, fun Z t x a ha z I hI => ?_, fun Z t t' x z I hI => ?_⟩
  · have hw : a ≫ Po.hom = Z.hom := by
      show a ≫ pullback.snd _ _ ≫ red J = Z.hom
      rw [← pullback.condition, ← Category.assoc, ha, Over.w]
    let ra : Z ⟶ Po := Over.homMk a hw
    have E := hf₀ Z ra z I hI
    rw [vσa _ _ z I hI, vσb _ _ z I hI, v₁ _ _ z I hI, hf₀1, map_one, _root_.one_mul] at E
    have e2 : ra.left ≫ π.left = (lift t x).left := ha
    rw [e2] at E
    exact E
  · have E := hf Z t t' x z I hI
    rw [v₁ _ _ z I hI, v₁ _ _ z I hI, v₁ _ _ z I hI, hf1, map_one, _root_.one_mul, Category.comp_id] at E
    exact E
end GlobalTheory.UU.BiLift
