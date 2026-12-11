-- Prove2me | solution 1 for GlobalTheory.BirigidLift.exists_lift
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-10T20:58:15.94477+00:00
-- url     : https://prove2.me/submissions/5d251a06-eba5-468c-a885-3336f8863249

import Mathlib
import Definitions.hex_3d.hex_64.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ExistsCrystalPairing_2ad229ba9dec169c
import Definitions.hex_b1.hex_37.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LiftLeftFst
import Definitions.hex_28.hex_50.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_BiadditiveOfTrivAxes
import Definitions.hex_be.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_IsAbelianSchemeOfIsGrpPullback
import Definitions.hex_65.hex_99.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_AbelianSchemeLawsWithoutCohomology
import Definitions.hex_ef.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_IsProjOverIffIsProperAndExistsIsAmpleLB
import Definitions.hex_e7.hex_35.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_SabPull
import Definitions.hex_6e.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsAdditiveLiftIff
import Theorems.hex_b0.hex_29.Thm_GlobalTheory_BirigidLift_triv_left
import Theorems.hex_41.hex_bf.Thm_GlobalTheory_BirigidLift_triv_right
import Theorems.hex_3d.hex_0f.Thm_GlobalTheory_BirigidLift_additive_of_triv
import Theorems.hex_3e.hex_67.Thm_GlobalTheory_BirigidLift_exists_relAmple_prod
import Theorems.hex_a7.hex_45.Thm_GlobalTheory_BirigidLift_exists_additive_lift_iff
import Theorems.hex_66.hex_23.Thm_Formalism_L2_Host_ActsAs_snd
import Theorems.hex_10.hex_45.Thm_GlobalTheory_AbDual_IsCorrForm_pull
import Theorems.hex_35.hex_93.Thm_GlobalTheory_AbDual_IsPerfect_swap
import Theorems.hex_89.hex_1a.Thm_GlobalTheory_AbLaw_CechOne_IsCocycle_swap
import Theorems.hex_ef.hex_e9.Thm_GlobalTheory_AmpleSpan_EmbedsBy_pull
import Theorems.hex_30.hex_d1.Thm_GlobalTheory_DeRham_IsPolForm_pull
import Theorems.hex_3e.hex_6b.Thm_GlobalTheory_EvenTriv_Compat_ev
import Theorems.hex_74.hex_a4.Thm_GlobalTheory_FormalPoint_IsPointOf_pull
import Theorems.hex_24.hex_06.Thm_GlobalTheory_FrameBiextId_hA
import Theorems.hex_eb.hex_6f.Thm_GlobalTheory_IsSymplecticBasisOfType_swap
import Theorems.hex_9f.hex_b1.Thm_GlobalTheory_IsSymplecticBasis_swap
import Theorems.hex_90.hex_96.Thm_GlobalTheory_IsSymplecticFamily_swap
import Theorems.hex_b2.hex_c6.Thm_GlobalTheory_IsoDesc_Eqns_ker
import Theorems.hex_22.hex_14.Thm_GlobalTheory_KS_InvHom_pull
import Theorems.hex_c7.hex_b9.Thm_GlobalTheory_ModFam_IsLev_pull
import Theorems.hex_a6.hex_92.Thm_GlobalTheory_MulPull_HasGen_pull
import Theorems.hex_59.hex_20.Thm_GlobalTheory_MulSplit_IsG_pull
import Theorems.hex_28.hex_4e.Thm_GlobalTheory_PolPull_isAbelianScheme_of_isGrpPullback
import Theorems.hex_bd.hex_1d.Thm_GlobalTheory_SS_FrobSub_Raises_pull
import Theorems.hex_e3.hex_90.Thm_GlobalTheory_SecRingIso_IsQuot_pull
import Theorems.hex_b3.hex_85.Thm_GlobalTheory_SqZero_IsAway_swap
import Theorems.hex_90.hex_26.Thm_GlobalTheory_TorsionLift_Im_pull
import Theorems.hex_e0.hex_ee.Thm_GlobalTheory_TorsionLift_Tp_pull
import Theorems.hex_ba.hex_ef.Thm_GlobalTheory_TorusCoord_IsPointOf_pull
import Theorems.hex_a2.hex_06.Thm_GlobalTheory_UU_IsWt_pull
import Theorems.hex_5e.hex_47.Thm_GlobalTheory_Weight_IsConj_pull
import Theorems.hex_e9.hex_7c.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_pull
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.AbLaw GlobalTheory.CechPic GlobalTheory.AbDual GlobalTheory.Cris GlobalTheory.DeRham
  GlobalTheory.Published
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.BirigidLift
variable {R R₀ : Type} [CommRing R] [CommRing R₀] {I : Ideal R} {κ : DividedPowers I} {π : R →+* R₀}
  {A B : Over (Sp R)} [GrpObj A] [GrpObj B] {A₀ B₀ : Over (Sp R₀)} [GrpObj A₀] [GrpObj B₀]
  {i : A₀.left ⟶ A.left} {j : B₀.left ⟶ B.left} {l : (A₀ ⊗ B₀).left ⟶ (A ⊗ B).left} {g g' : ℕ}
namespace GlobalTheory.BirigidLift
theorem _root_.solution (HG : GrothendieckDeformation) (HR : AbelianDeRham) (HD : AbelianDualCrystal)
    (hκ : IsNilDP κ) (hπ : Function.Surjective π) (hI : RingHom.ker π = I)
    (hA : IsAbelianScheme A) (hg : SmoothOfRelativeDimension g A.hom) (hB : IsAbelianScheme B)
    (hg' : SmoothOfRelativeDimension g' B.hom) (h : IsGrpPullback A₀ A (spMap π) i)
    (k : IsGrpPullback B₀ B (spMap π) j) (l₁ : l ≫ (fst A B).left = (fst A₀ B₀).left ≫ i)
    (l₂ : l ≫ (snd A B).left = (snd A₀ B₀).left ≫ j)
    {L : LB A₀.left} (hL : L.IsLB) (aL : Out.RelAmple A₀ L) {M : LB B₀.left} (hM : M.IsLB) (aM : Out.RelAmple B₀ M)
    {P₀ : LB (A₀ ⊗ B₀).left} (hP₀ : P₀.IsLB) (h₁ : Triv (ev P₀ (1 : B₀ ⟶ A₀) (𝟙 B₀)))
    (h₂ : Triv (ev P₀ (𝟙 A₀) (1 : A₀ ⟶ B₀)))
    {φ₀ : Crys κ (spMap π) A₀ →ₗ[R] Crys κ (spMap π) B₀ →ₗ[R] R} (hφ₀ : IsCorrForm κ (spMap π) A₀ B₀ P₀ φ₀)
    (z : ∀ a ∈ liftFil κ h, ∀ b ∈ liftFil κ k, φ₀ a b = 0) :
    ∃ P : LB (A ⊗ B).left, P.IsLB ∧ Triv (ev P (1 : B ⟶ A) (𝟙 B)) ∧ Triv (ev P (𝟙 A) (1 : A ⟶ B)) ∧
      IsAdditive P ∧ IsAdditive (swap P) ∧ LBIso (P.pull l) P₀ := by
  have hA₀ := PolPull.isAbelianScheme_of_isGrpPullback hA h
  have hB₀ := PolPull.isAbelianScheme_of_isGrpPullback hB k
  obtain ⟨H, hH, aH⟩ := exists_relAmple_prod hA₀ hB₀ hL aL hM aM
  obtain ⟨a₁, a₂⟩ := additive_of_triv hA₀ hB₀ hH aH hP₀ h₁ h₂
  obtain ⟨P, hP, b₁, b₂, e⟩ :=
    (exists_additive_lift_iff HG HR HD hκ hπ hI hA hg hB hg' h k l₁ l₂ hP₀ a₁ a₂ hφ₀).2 z
  exact ⟨P, hP, triv_left hP b₁, triv_right hP b₂, b₁, b₂, e⟩
end GlobalTheory.BirigidLift
