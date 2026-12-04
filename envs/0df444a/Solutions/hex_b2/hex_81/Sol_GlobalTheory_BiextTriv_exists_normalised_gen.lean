-- Prove2me | solution 1 for GlobalTheory.BiextTriv.exists_normalised_gen
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T10:29:08.613292+00:00
-- url     : https://prove2.me/submissions/7fcccc29-c9f2-4dad-acb3-5cd97135dfdf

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
import Theorems.hex_c6.hex_2e.Thm_GlobalTheory_BiextTriv_comp_unitSec
import Theorems.hex_33.hex_05.Thm_GlobalTheory_BiextTriv_exists_gen_of_rep
import Theorems.hex_b2.hex_5f.Thm_GlobalTheory_BiextTriv_rep_val
import Theorems.hex_00.hex_7f.Thm_GlobalTheory_BiextTriv_char_eq_zero
import Theorems.hex_99.hex_98.Thm_GlobalTheory_BiextTriv_exists_isNormGen
import Theorems.hex_81.hex_dc.Thm_GlobalTheory_BiextTriv_exists_inter
import Theorems.hex_12.hex_d4.Thm_GlobalTheory_BiextTriv_exists_compare
import Theorems.hex_20.hex_58.Thm_GlobalTheory_BiextTriv_IsNormGen_twist
import Theorems.hex_5e.hex_69.Thm_GlobalTheory_Descent_freeIso_hom
import Theorems.hex_5e.hex_a3.Thm_GlobalTheory_GeneratorLaw_Rep_congr
import Theorems.hex_f9.hex_8c.Thm_GlobalTheory_GeneratorLaw_Rep_exists_unit
import Theorems.hex_a6.hex_ec.Thm_GlobalTheory_LB_pullbackIso_hom
import Theorems.hex_f3.hex_c6.Thm_GlobalTheory_QCoh_germLinear_apply
import Theorems.hex_45.hex_23.Thm_GlobalTheory_QCoh_homAppLinear_apply
import Theorems.hex_7d.hex_4e.Thm_GlobalTheory_QCoh_resBasicOpen_apply
import Theorems.hex_1b.hex_0a.Thm_GlobalTheory_QCoh_resLinear_apply
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_8b.hex_1d.Thm_P2M_GlobalTheory_pic_groupAlgebra_of_isIntegrallyClosed__4f9bdb8fe068
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_dd.hex_b5.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_glue_gen
import Theorems.hex_e5.hex_5d.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gm_inj
import Theorems.hex_c1.hex_4c.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_unit_ext
import Theorems.hex_3f.hex_8c.Thm_ReciprocityTheory_ChartRestriction_G_Pdiv_PullbackComparison_unit_ext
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
variable {X₀ : Scheme.{0}} {L : LB X₀}
variable {K : Type} [Fintype K] (φ : K → ((splitTorus S X ⊗ Y).left ⟶ X₀)) (ε : K → ℤ)
variable {φ ε}
namespace GlobalTheory.BiextTriv
theorem _root_.solution [Module.Free ℤ X] [IsIntegral Y.left]
    (hY : ∀ U : Y.left.affineOpens, Nonempty U.1 → IsIntegrallyClosed Γ(U.1.toScheme, ⊤)) (hL : L.IsLB)
    (h : ∀ (V : Type) [CommGroup V] (k : (Y.left ⟶ X₀) → V), ∏ i, k (unitSec X Y ≫ φ i) ^ ε i = 1) :
    ∃ s : LB.Gen (LB.LinComb L φ ε), s.IsGen ∧ Normalised (L := L) fun _ r z J => val s r z J := by
  let I := {U : Y.left.affineOpens // Nonempty U.1}
  let A : I → Over S := fun U => Over.mk (U.1.1.ι ≫ Y.hom)
  let a : ∀ U, A U ⟶ Y := fun U => Over.homMk U.1.1.ι rfl
  have oa : ∀ U, IsOpenImmersion (a U).left := fun U => inferInstanceAs (IsOpenImmersion U.1.1.ι)
  have na : ∀ U, Nonempty (A U).left := fun U => U.2
  have cov : ∀ p : Y.left, ∃ U : I, p ∈ U.1.1 := fun p => by
    obtain ⟨_, ⟨U, hU, rfl⟩, hp, -⟩ :=
      Y.left.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ p) isOpen_univ
    exact ⟨⟨⟨U, hU⟩, ⟨p, hp⟩⟩, hp⟩
  have loc : ∀ U, ∃ F : Vals L _, IsNormGen φ ε (a U) F := fun U => by
    have : IsAffine (A U).left := U.1.2
    have : IsIntegral (A U).left := isIntegral_of_isOpenImmersion (a U).left
    have : IsIntegrallyClosed Γ((A U).left, ⊤) := hY U.1 U.2
    exact exists_isNormGen hL h (a U)
  choose F₀ hF₀ using loc
  obtain ⟨U₀, -⟩ := cov (Classical.arbitrary _)
  have adj : ∀ U, ∃ F : Vals L _, IsNormGen φ ε (a U) F ∧ ∀ (Z : Over S) (t : Z ⟶ splitTorus S X) (y : Z ⟶ A U)
      (y' : Z ⟶ A U₀), y ≫ a U = y' ≫ a U₀ → ∀ (z : Z.left) (J), Good L z J →
        F _ (lift t y).left z J = F₀ U₀ _ (lift t y').left z J := fun U => by
    obtain ⟨χ, hχ⟩ := exists_compare hL (hF₀ U) (hF₀ U₀)
    obtain ⟨F, hF, hv⟩ := (hF₀ U).twist χ
    exact ⟨F, hF, fun Z t y y' hy z J hJ => by rw [hv, hχ Z t y y' hy z J hJ, inv_mul_cancel_left]⟩
  choose F hF hv using adj
  have agr : ∀ U U' (Z : Over S) (t : Z ⟶ splitTorus S X) (y : Z ⟶ A U) (y' : Z ⟶ A U'), y ≫ a U = y' ≫ a U' →
      ∀ (z : Z.left) (J), Good L z J → F U _ (lift t y).left z J = F U' _ (lift t y').left z J := fun U U' => by
    obtain ⟨χ, hχ⟩ := exists_compare hL (hF U) (hF U')
    obtain ⟨C, c, d, _, _, hcd, -⟩ := exists_inter (a U) (a U')
    have : IsOpenImmersion (c ≫ a U).left := inferInstanceAs (IsOpenImmersion (c.left ≫ (a U).left))
    obtain ⟨C', c', d', _, _, hcd', -⟩ := exists_inter (c ≫ a U) (a U₀)
    obtain rfl : χ = 0 := char_eq_zero (Y := C') fun Z t w z => by
      obtain ⟨J, hJ⟩ := exists_good_pt hL z
      have e := hχ Z t (w ≫ c' ≫ c) (w ≫ c' ≫ d) (by simp only [Category.assoc, hcd]) z J hJ
      rw [hv U Z t _ (w ≫ d') (by simp only [Category.assoc, ← hcd']) z J hJ,
        hv U' Z t _ (w ≫ d') (by simp only [Category.assoc, ← hcd', hcd]) z J hJ] at e
      exact (right_eq_mul.1 e)
    intro Z t y y' hy z J hJ
    rw [hχ Z t y y' hy z J hJ, chV_zero, map_one, _root_.one_mul]
  let W : I → (splitTorus S X ⊗ Y).left.Opens := fun U => (snd (splitTorus S X) Y).left ⁻¹ᵁ U.1.1
  let B : I → Over S := fun U => Over.mk ((W U).ι ≫ (splitTorus S X ⊗ Y).hom)
  let w : ∀ U, B U ⟶ splitTorus S X ⊗ Y := fun U => Over.homMk (W U).ι rfl
  have ey : ∀ U, ∃ y : B U ⟶ A U, y ≫ a U = w U ≫ snd _ _ := fun U =>
    ⟨Over.homMk ((snd (splitTorus S X) Y).left ∣_ U.1.1) (by
      show _ ≫ U.1.1.ι ≫ Y.hom = (W U).ι ≫ _
      rw [← Category.assoc, morphismRestrict_ι, Category.assoc, Over.w]),
      Over.OverMorphism.ext (morphismRestrict_ι _ _)⟩
  choose y hy using ey
  have em : ∀ U, (lift (w U ≫ fst _ _) (y U)).left ≫ (splitTorus S X ◁ a U).left = (W U).ι := fun U => by
    rw [← Over.comp_left, lift_whiskerLeft, hy, ← comp_lift, lift_fst_snd, Category.comp_id]; rfl
  have gl : ∀ U, ∃ t : LB.Gen (LB.LinComb L (fun i => (W U).ι ≫ φ i) ε), t.IsGen ∧ ∀ (Z : Over S) (r : Z ⟶ B U) z J,
      Good L z J → val t r.left z J = F U _ (lift (r ≫ w U ≫ fst _ _) (r ≫ y U)).left z J := fun U => by
    obtain ⟨t, ht, hv⟩ := exists_gen_of_rep hL (fun i => (W U).ι ≫ φ i) ε
      ((hF U).1.pull (lift (w U ≫ fst _ _) (y U)).left) fun V _ k => by simp only [← Category.assoc, em]
    refine ⟨t, ht, fun Z r z J hJ => (hv _ _ z J hJ).trans ?_⟩
    rw [← comp_lift]; rfl
  choose t ht htv using gl
  obtain ⟨s, hs, hsv⟩ := glue_gen hL φ ε W (fun p => cov _) t ht fun U U' Z r r' z J hJ hr => by
    let Z' : Over S := Over.mk (r ≫ (B U).hom)
    let ρ : Z' ⟶ B U := Over.homMk r rfl
    let ρ' : Z' ⟶ B U' := Over.homMk r' (by
      show r' ≫ (W U').ι ≫ _ = r ≫ (W U).ι ≫ _
      rw [← Category.assoc, ← hr, Category.assoc])
    have e : ρ ≫ w U = ρ' ≫ w U' := Over.OverMorphism.ext hr
    refine (htv U Z' ρ z J hJ).trans (Eq.trans ?_ (htv U' Z' ρ' z J hJ).symm)
    rw [← Category.assoc ρ', ← e, Category.assoc]
    exact agr U U' Z' _ _ _ (by rw [Category.assoc, Category.assoc, hy, hy, reassoc_of% e]) z J hJ
  refine ⟨s, hs, ?_⟩
  obtain ⟨ρ, hρ⟩ := (((rep_val hs).pull (unitSec X Y)).congr (σ' := fun _ _ _ => 1) fun V _ k => h V k).exists_unit hL
  have h1 : ρ = 1 := unit_ext fun p _ => by
    obtain ⟨U, hU⟩ := cov p
    let z : (A U).left := ⟨p, hU⟩
    obtain ⟨J, hJ⟩ := exists_good_pt hL z
    refine (gm_inj (a U).left z (U := ⊤) (U' := ⊤) trivial trivial (a := ρ) (b := 1) ?_)
    let r : A U ⟶ B U := Over.homMk (IsOpenImmersion.lift (W U).ι ((a U).left ≫ unitSec X Y) (by
      rintro _ ⟨q, rfl⟩
      rw [Scheme.Opens.range_ι]
      have : ((a U).left ≫ unitSec X Y) ≫ (snd (splitTorus S X) Y).left = (a U).left := by
        rw [comp_unitSec, ← Over.comp_left, lift_snd]
      exact (congrArg (fun m => m q ∈ U.1.1) this).mpr q.2)) (by
      refine (IsOpenImmersion.lift_fac_assoc _ _ _ _).trans ?_
      rw [comp_unitSec, Over.w])
    have hr : r ≫ w U = lift 1 (a U) :=
      Over.OverMorphism.ext ((IsOpenImmersion.lift_fac _ _ _).trans (comp_unitSec _))
    rw [hρ _ _ z J hJ, map_one, comp_unitSec, ← hr]
    refine (hsv U _ r.left z J hJ).trans ((htv U _ r z J hJ).trans ?_)
    rw [reassoc_of% hr, lift_fst]
    exact (hF U).2 _ _ z J hJ
  intro Z q z J hJ
  rw [← comp_unitSec]
  exact (hρ _ _ z J hJ).symm.trans (by rw [h1, map_one])
end GlobalTheory.BiextTriv
