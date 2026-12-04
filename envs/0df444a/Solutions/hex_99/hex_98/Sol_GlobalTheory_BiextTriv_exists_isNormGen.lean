-- Prove2me | solution 1 for GlobalTheory.BiextTriv.exists_isNormGen
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T09:59:29.994309+00:00
-- url     : https://prove2.me/submissions/0bf7ef1a-f319-4d30-ac4b-1d5dcfcc0ca9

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
import Theorems.hex_ff.hex_df.Thm_GlobalTheory_BiextTriv_exists_gen_of_pull
import Theorems.hex_1d.hex_f6.Thm_GlobalTheory_BiextTriv_exists_gen_pull
import Theorems.hex_c6.hex_2e.Thm_GlobalTheory_BiextTriv_comp_unitSec
import Theorems.hex_e6.hex_76.Thm_GlobalTheory_BiextTriv_pic_injective
import Theorems.hex_33.hex_05.Thm_GlobalTheory_BiextTriv_exists_gen_of_rep
import Theorems.hex_b2.hex_5f.Thm_GlobalTheory_BiextTriv_rep_val
import Theorems.hex_5e.hex_69.Thm_GlobalTheory_Descent_freeIso_hom
import Theorems.hex_5e.hex_a3.Thm_GlobalTheory_GeneratorLaw_Rep_congr
import Theorems.hex_17.hex_9b.Thm_GlobalTheory_GeneratorLaw_Rep_inv
import Theorems.hex_87.hex_ea.Thm_GlobalTheory_GeneratorLaw_Rep_mul
import Theorems.hex_1e.hex_b8.Thm_GlobalTheory_GeneratorLaw_Rep_unit
import Theorems.hex_a6.hex_ec.Thm_GlobalTheory_LB_pullbackIso_hom
import Theorems.hex_f3.hex_c6.Thm_GlobalTheory_QCoh_germLinear_apply
import Theorems.hex_45.hex_23.Thm_GlobalTheory_QCoh_homAppLinear_apply
import Theorems.hex_7d.hex_4e.Thm_GlobalTheory_QCoh_resBasicOpen_apply
import Theorems.hex_1b.hex_0a.Thm_GlobalTheory_QCoh_resLinear_apply
import Theorems.hex_f5.hex_be.Thm_GlobalTheory_UU_IsWt_inv
import Theorems.hex_32.hex_da.Thm_GlobalTheory_UU_IsWt_mul
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_8b.hex_1d.Thm_P2M_GlobalTheory_pic_groupAlgebra_of_isIntegrallyClosed__4f9bdb8fe068
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_7e.hex_dd.Thm_ReciprocityTheory_ChartRestriction_G_Semi_LB_isLB_linComb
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
theorem _root_.solution [Module.Free ℤ X] (hL : L.IsLB)
    (h : ∀ (V : Type) [CommGroup V] (k : (Y.left ⟶ X₀) → V), ∏ i, k (unitSec X Y ≫ φ i) ^ ε i = 1)
    {A : Over S} (a : A ⟶ Y) [IsAffine A.left] [IsDomain Γ(A.left, ⊤)] [IsIntegrallyClosed Γ(A.left, ⊤)] :
    ∃ F : Vals L _, IsNormGen φ ε a F := by
  have e : unitSec X A ≫ (splitTorus S X ◁ a).left = a.left ≫ unitSec X Y := by
    rw [comp_unitSec, unitSec, ← Over.comp_left, lift_whiskerLeft, Category.id_comp]
  have h' : ∀ {W : Scheme.{0}} (r : W ⟶ A.left) (V : Type) [CommGroup V] (k : (W ⟶ X₀) → V),
      ∏ i, k (r ≫ unitSec X A ≫ (splitTorus S X ◁ a).left ≫ φ i) ^ ε i = 1 := fun r V _ k => by
    simp only [← Category.assoc (unitSec X A), e, Category.assoc]
    exact h V fun q => k (r ≫ a.left ≫ q)
  have : IsAffine (splitTorus S X ⊗ A).left := by
    have : IsAffineHom (snd (splitTorus S X) A).left := isAffineHom_isStableUnderBaseChange.of_isPullback
      (IsPullback.of_hasPullback (splitTorus S X).hom A.hom) (Diag.isAffineHom_hom S X)
    exact isAffine_of_isAffineHom (snd (splitTorus S X) A).left
  obtain ⟨t₀, ht₀, -⟩ := exists_gen_of_rep hL (fun i => unitSec X A ≫ (splitTorus S X ◁ a).left ≫ φ i) ε
    (Rep.unit 1) fun V _ k => by simpa only [Category.id_comp] using (h' (𝟙 _) V k).symm
  obtain ⟨t, ht⟩ := exists_gen_of_pull (unitSec X A) pic_injective (LB.isLB_linComb hL _ ε)
    (exists_gen_pull (unitSec X A) t₀ ht₀)
  refine ⟨_, ((rep_val ht).mul ((rep_val ht).pull ((snd (splitTorus S X) A).left ≫ unitSec X A)).inv).congr
    fun V _ k => ?_, fun Z y z J hJ => ?_⟩
  · simp only [Category.assoc, h', inv_one, _root_.mul_one]
  · show _ * _ = _
    rw [← Category.assoc, ← Over.comp_left, lift_snd, comp_unitSec, mul_inv_cancel]
end GlobalTheory.BiextTriv
