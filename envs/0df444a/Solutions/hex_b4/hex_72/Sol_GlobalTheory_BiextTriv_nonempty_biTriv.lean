-- Prove2me | solution 1 for GlobalTheory.BiextTriv.nonempty_biTriv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T10:13:08.388188+00:00
-- url     : https://prove2.me/submissions/0affa8b9-6b3c-44d4-9907-e5476959fe7d

import Mathlib
import Definitions.hex_6e.hex_57.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_CubeVal
import Definitions.hex_e6.hex_60.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_RosVal
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_81.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_IsNsmul
import Definitions.hex_96.hex_31.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_QkToAkU
import Definitions.hex_4f.hex_f8.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_PointEqOfSubsingleton
import Definitions.hex_7f.hex_8d.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_ExistsUniqueTorusCompat
import Definitions.hex_35.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_ExistsIsGenOfUniqueFactorizationMonoid
import Definitions.hex_b3.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_RestrictPullbackIsoHomAppPullbackSections
import Definitions.hex_5f.hex_72.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_BijectiveToPushforwardComp
import Definitions.hex_f7.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_IsDomainAndIsIntegrallyClosedAtPrimeOfSmoothOfCo
import Definitions.hex_f3.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_UniqueFactorizationMonoidAddMonoidAlgebraOfFree
import Definitions.hex_6d.hex_da.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_ExistsUniqueCharacterOfMul
import Definitions.hex_21.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_IsIntegralOfSmoothFieldOfConnectedSpace
import Definitions.hex_35.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_ExistsGrpObjSplitExtensionOfGenerators
import Definitions.hex_5a.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ConnectedSpaceOfSection
import Definitions.hex_51.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsNormalisedGen
import Theorems.hex_a7.hex_c5.Thm_GlobalTheory_BiextTriv_exists_char_of_rep
import Theorems.hex_b5.hex_1b.Thm_GlobalTheory_BiextTriv_rep_lam
import Theorems.hex_ca.hex_1c.Thm_GlobalTheory_BiextTriv_rep_cub
import Theorems.hex_5e.hex_69.Thm_GlobalTheory_Descent_freeIso_hom
import Theorems.hex_5e.hex_a3.Thm_GlobalTheory_GeneratorLaw_Rep_congr
import Theorems.hex_17.hex_9b.Thm_GlobalTheory_GeneratorLaw_Rep_inv
import Theorems.hex_87.hex_ea.Thm_GlobalTheory_GeneratorLaw_Rep_mul
import Theorems.hex_a6.hex_ec.Thm_GlobalTheory_LB_pullbackIso_hom
import Theorems.hex_f3.hex_c6.Thm_GlobalTheory_QCoh_germLinear_apply
import Theorems.hex_45.hex_23.Thm_GlobalTheory_QCoh_homAppLinear_apply
import Theorems.hex_7d.hex_4e.Thm_GlobalTheory_QCoh_resBasicOpen_apply
import Theorems.hex_1b.hex_0a.Thm_GlobalTheory_QCoh_resLinear_apply
import Theorems.hex_f5.hex_be.Thm_GlobalTheory_UU_IsWt_inv
import Theorems.hex_32.hex_da.Thm_GlobalTheory_UU_IsWt_mul
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_8b.hex_1d.Thm_P2M_GlobalTheory_pic_groupAlgebra_of_isIntegrallyClosed__4f9bdb8fe068
import Theorems.hex_d0.hex_5f.Thm_P2M_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsCub_face__944b82dcaa95
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_0f.hex_3c.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_isCub_cubV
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



set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.UU
noncomputable section
open GlobalTheory GlobalTheory.BiextTriv
open GlobalTheory.GeneratorLaw GlobalTheory.TorusUnit
variable {S : Scheme.{0}} {X : Type} [AddCommGroup X] {Y : Over S}
variable {G : Over S} [GrpObj G] [IsCommMonObj G] {L : RigLB G} (c : CubicalStr G L) (i : splitTorus S X ⟶ G)
namespace GlobalTheory.BiextTriv
theorem _root_.solution [Module.Free ℤ X] [IsMonHom i] [IsIntegral (splitTorus S X ⊗ G).left] [IsIntegral (G ⊗ G).left]
    {s : LB.Gen (LB.LinComb L.L (lamφ i) Oε)} (hs : s.IsGen)
    (h₁ : Normalised (L := L.L) fun _ r z J => val s r z J)
    (h₂ : ∀ (Z : Over S) (t : Z ⟶ splitTorus S X) (z : Z.left) (J), Good L.L z J →
      val s (lift t (1 : Z ⟶ G)).left z J = 1) : Nonempty (BiTriv c i) := by
  have key : ∀ (Y : Over S) [IsIntegral Y.left] (t t₁ t₂ : splitTorus S X ⊗ Y ⟶ splitTorus S X)
      (x x₁ x₂ a b d : splitTorus S X ⊗ Y ⟶ G),
      (∀ (V : Type) [CommGroup V] (h : (_ ⟶ G.left) → V), lamForm i t x V h * (h (a * b * d).left * (h (a * b).left)⁻¹ *
        (h (a * d).left)⁻¹ * (h (b * d).left)⁻¹ * h a.left * h b.left * h d.left *
        (h (1 : splitTorus S X ⊗ Y ⟶ G).left)⁻¹ * lamForm i t₁ x₁ V h * lamForm i t₂ x₂ V h)⁻¹ = 1) →
      ∀ P : ∀ Z : Over S, (Z ⟶ splitTorus S X ⊗ Y) → ∀ z : Z.left, ((Z.left ⟶ G.left) → L.L.ι) → Prop,
      (∀ Z r z J, P Z r z J ↔ val s (lift (r ≫ t) (r ≫ x)).left z J = cubV c z J (r ≫ a) (r ≫ b) (r ≫ d) *
        val s (lift (r ≫ t₁) (r ≫ x₁)).left z J * val s (lift (r ≫ t₂) (r ≫ x₂)).left z J) →
      (∀ Z y z J, Good L.L z J → P Z (lift 1 y) z J) →
      (∀ Z τ, ∃ y, ∀ z J, Good L.L z J → P Z (lift τ y) z J) →
      ∀ Z τ y z J, Good L.L z J → P Z (lift τ y) z J := by
    intro Y _ t t₁ t₂ x x₁ x₂ a b d hF P hP p₁ p₂
    have R := ((rep_lam i hs t x).mul (((rep_cub c a b d).mul (rep_lam i hs t₁ x₁)).mul
      (rep_lam i hs t₂ x₂)).inv).congr (σ' := fun _ _ _ => 1) hF
    have hP' : ∀ (Z : Over S) (r : Z ⟶ splitTorus S X ⊗ Y) z J, P Z r z J ↔ val s (r.left ≫ (lift t x).left) z J *
        (val (L := L.L) (φ := thφ G (x3 G)) (ε := thε) c.t (r.left ≫ (lift a (lift b d)).left) z J *
          val s (r.left ≫ (lift t₁ x₁).left) z J * val s (r.left ≫ (lift t₂ x₂).left) z J)⁻¹ = 1 := fun Z r z J => by
      rw [hP, mul_inv_eq_one]
      simp only [← Over.comp_left, comp_lift, cubV]
    obtain ⟨χ, hχ⟩ := exists_char_of_rep L.isLB R fun Z y z J hJ => (hP' _ _ _ _).1 (p₁ Z y z J hJ)
    intro Z τ y z J hJ
    obtain ⟨y', hy'⟩ := p₂ Z τ
    exact (hP' _ _ _ _).2 ((hχ Z τ y z J hJ).trans ((hχ Z τ y' z J hJ).symm.trans ((hP' _ _ _ _).1 (hy' z J hJ))))
  refine ⟨⟨s, hs, fun Z t t' x z J hJ => ?_, fun Z t x x' z J hJ => ?_⟩⟩
  · have := key (splitTorus S X ⊗ G) (fst _ _ * (snd _ _ ≫ fst _ _)) (fst _ _) (snd _ _ ≫ fst _ _)
      (snd _ _ ≫ snd _ _) (snd _ _ ≫ snd _ _) (snd _ _ ≫ snd _ _) (fst _ _ ≫ i) ((snd _ _ ≫ fst _ _) ≫ i)
      (snd _ _ ≫ snd _ _) (fun V _ h => by
        simp only [lamForm, MonObj.mul_comp]
        apply Additive.ofMul.injective
        simp only [ofMul_mul, ofMul_inv, ofMul_one]
        abel) _ (fun _ _ _ _ => Iff.rfl)
      (fun Z y z J hJ => by
        have e := h₁ Z (y ≫ snd _ _) z J hJ
        simp only [MonObj.comp_mul, Category.assoc, lift_fst_assoc, lift_snd_assoc, lift_fst, MonObj.one_comp,
          (isCub_cubV c hJ).face, _root_.one_mul] at e ⊢
        rw [e, _root_.one_mul])
      (fun Z τ => ⟨lift 1 1, fun z J hJ => by
        simp only [MonObj.comp_mul, Category.assoc, lift_fst_assoc, lift_snd_assoc, lift_fst, lift_snd, MonObj.one_comp,
          (isCub_cubV c hJ).face₃, _root_.one_mul, _root_.mul_one, h₂ Z _ z J hJ]⟩) Z t (lift t' x) z J hJ
    simpa only [MonObj.comp_mul, Category.assoc, lift_fst_assoc, lift_snd_assoc, lift_fst, lift_snd] using this
  · have := key (G ⊗ G) (fst _ _) (fst _ _) (fst _ _) ((snd _ _ ≫ fst _ _) * (snd _ _ ≫ snd _ _))
      (snd _ _ ≫ fst _ _) (snd _ _ ≫ snd _ _) (fst _ _ ≫ i) (snd _ _ ≫ fst _ _)
      (snd _ _ ≫ snd _ _) (fun V _ h => by
        simp only [lamForm, _root_.mul_assoc (fst (splitTorus S X) (G ⊗ G) ≫ i)]
        apply Additive.ofMul.injective
        simp only [ofMul_mul, ofMul_inv, ofMul_one]
        abel) _ (fun _ _ _ _ => Iff.rfl)
      (fun Z y z J hJ => by
        have e : ∀ x, val s (lift (1 : Z ⟶ splitTorus S X) x).left z J = 1 := fun x => h₁ Z x z J hJ
        simp only [lift_fst_assoc, lift_fst, MonObj.one_comp, (isCub_cubV c hJ).face, _root_.one_mul, e])
      (fun Z τ => ⟨lift 1 1, fun z J hJ => by
        simp only [MonObj.comp_mul, Category.assoc, lift_fst_assoc, lift_snd_assoc, lift_fst, lift_snd, MonObj.one_comp,
          (isCub_cubV c hJ).face₃, _root_.one_mul, _root_.mul_one, h₂ Z _ z J hJ]⟩) Z t (lift x x') z J hJ
    simpa only [MonObj.comp_mul, Category.assoc, lift_fst_assoc, lift_snd_assoc, lift_fst, lift_snd] using this
end GlobalTheory.BiextTriv
