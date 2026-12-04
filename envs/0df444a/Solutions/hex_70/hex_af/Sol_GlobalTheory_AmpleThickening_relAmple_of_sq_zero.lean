-- Prove2me | solution 1 for GlobalTheory.AmpleThickening.relAmple_of_sq_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T09:59:53.887157+00:00
-- url     : https://prove2.me/submissions/ed78dc51-d742-4029-9bee-bc0c528b9f72

import Mathlib
import Definitions.hex_27.hex_bd.Def_Development_AbelianVarietyTheory_Definitions_AbelianSchemeLaws_FirstCohomologyVanishesSpecOfIsLocalRing
import Definitions.hex_33.hex_3a.Def_Development_AbelianVarietyTheory_Definitions_AbelianSchemeLaws_IsScalarTowerOfAlgebraMapEq
import Definitions.hex_6e.hex_57.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_CubeVal
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_81.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_IsNsmul
import Definitions.hex_96.hex_31.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_QkToAkU
import Definitions.hex_ef.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_IsProjOverIffIsProperAndExistsIsAmpleLB
import Definitions.hex_2b.hex_92.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_IsProperAndGeometricallyConnectedOfIsNilpotent
import Definitions.hex_ba.hex_09.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_RelAmpleIffVeryAmpleBy
import Definitions.hex_6d.hex_05.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsIsAffineOpenPreimageEqOfIsNilpotent
import Definitions.hex_9e.hex_83.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_MulEqZeroOfAppEqZero
import Definitions.hex_36.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_SecOnPullSurjectiveOfSurjective
import Definitions.hex_32.hex_40.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsPowSectionStatement
import Definitions.hex_33.hex_31.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_RelAmpleLiftSquareZeroThickening
import Theorems.hex_cd.hex_99.Thm_GlobalTheory_AmpleThickening_surjective_spec_of_isNilpotent_ker
import Theorems.hex_95.hex_57.Thm_GlobalTheory_AmpleThickening_exists_sec_lbPow_of_pw
import Theorems.hex_e7.hex_4c.Thm_GlobalTheory_AbLaw_secOn_pull_surjective_of_surjective
import Theorems.hex_94.hex_d7.Thm_GlobalTheory_AffineThickening_exists_isAffineOpen_preimage_eq_of_isNilpotent
import Theorems.hex_f7.hex_b6.Thm_GlobalTheory_IsAmpleLB_of_lbIso
import Theorems.hex_4b.hex_08.Thm_GlobalTheory_IsGenerated_of_lbIso
import Theorems.hex_88.hex_1e.Thm_GlobalTheory_NilProper_isSeparated_of_comp_surjective
import Theorems.hex_68.hex_f2.Thm_GlobalTheory_SquareZero_mul_eq_zero_of_app_eq_zero
import Theorems.hex_3e.hex_93.Thm_GlobalTheory_Unif_relAmple_iff_veryAmpleBy
import Theorems.hex_78.hex_b3.Thm_GlobalTheory_exists_sec_nonzeroLocus_eq_of_lbIso
import Theorems.hex_0f.hex_28.Thm_GlobalTheory_isAmpleLB_of_relAmple_of_isAffine
import Theorems.hex_fd.hex_e1.Thm_GlobalTheory_isLB_lbPow
import Theorems.hex_c0.hex_8f.Thm_GlobalTheory_isProper_of_veryAmpleBy
import Theorems.hex_97.hex_b0.Thm_GlobalTheory_lbIso_lbPow_pull
import Theorems.hex_74.hex_46.Thm_GlobalTheory_nonzeroLocus_secOfPowPow
import Theorems.hex_d5.hex_70.Thm_GlobalTheory_relAmple_iff_isAmpleLB_of_isAffine
import Theorems.hex_cd.hex_a4.Thm_P2M_GlobalTheory_T_exists_pow_section__d79575fec99a
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_a9.hex_70.Thm_ReciprocityTheory_ChartRestriction_G_Semi_LB_isLB_pull


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.AbLaw
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.AmpleThickening
namespace GlobalTheory.AmpleThickening
theorem _root_.solution : ∀ (A A' : Type) [CommRing A] [CommRing A'] (g : A →+* A'), Function.Surjective g → RingHom.ker g ^ 2 = ⊥ → ∀ (X : Over (Spec (CommRingCat.of A))) (X' : Over (Spec (CommRingCat.of A'))) (β : X'.left ⟶ X.left), IsPullback β X'.hom X.hom (Spec.map (CommRingCat.ofHom g)) → LocallyOfFiniteType X.hom → ∀ (L : LB X.left) (L' : LB X'.left), L.IsLB → L'.IsLB → LBIso L' (L.pull β) → RelAmple X' L' → RelAmple X L := by
  intro A A' _ _ g hg h2 X X' β hβ _ L L' hL hL' hw hA
  have hn : IsNilpotent (RingHom.ker g) := ⟨2, h2⟩
  obtain ⟨d, -, m, s', hs'⟩ := (Unif.relAmple_iff_veryAmpleBy A' X' L' hL').1 hA
  have hP' : IsProper X'.hom := isProper_of_veryAmpleBy hs'
  have hs : Surjective (Spec.map (CommRingCat.ofHom g)) := surjective_spec_of_isNilpotent_ker g hg hn
  have hc : IsClosedImmersion (Spec.map (CommRingCat.ofHom g)) := .spec_of_surjective _ hg
  have : Surjective β := MorphismProperty.of_isPullback (P := @Surjective) hβ.flip hs
  have : IsClosedImmersion β := MorphismProperty.of_isPullback (P := @IsClosedImmersion) hβ.flip hc
  have hp : IsProper (β ≫ X.hom) := by rw [hβ.w]; infer_instance
  have : UniversallyClosed X.hom := UniversallyClosed.of_comp_surjective β X.hom
  have : IsSeparated X.hom := NilProper.isSeparated_of_comp_surjective β X.hom
  have : IsProper X.hom := {}
  have : CompactSpace X.left := QuasiCompact.compactSpace_of_compactSpace X.hom
  have : QuasiSeparatedSpace X.left := quasiSeparatedSpace_of_quasiSeparated X.hom
  have h : IsAmpleLB (L.pull β) :=
    (isAmpleLB_of_relAmple_of_isAffine X' hL' hA).of_lbIso (LB.isLB_pull hL β) hw.symm
  refine (relAmple_iff_isAmpleLB_of_isAffine X hL).2 ⟨hL, inferInstance, fun x => ?_⟩
  obtain ⟨z, rfl⟩ := β.surjective x
  obtain ⟨n, hn₁, s, hz, ha⟩ := h.exists_affine z
  have hH := isLB_lbPow hL n
  obtain ⟨s₀, hs₀⟩ := exists_sec_nonzeroLocus_eq_of_lbIso (LB.isLB_pull hH β) (isLB_lbPow h.isLB n)
    (lbIso_lbPow_pull hL β n).symm s
  obtain ⟨D, hD, e⟩ := AffineThickening.exists_isAffineOpen_preimage_eq_of_isNilpotent A A' g hg hn _ _ X.hom X'.hom
    β hβ _ ha
  obtain ⟨t, ht⟩ := secOn_pull_surjective_of_surjective A A' g hg _ _ X.hom X'.hom β hβ _ hH D hD
    (GlobalTheory.LB.ofSec s₀ (β ⁻¹ᵁ D))
  obtain ⟨k, hk, σ, hσ⟩ := GlobalTheory.T.exists_pow_section' _ _ β
    (SquareZero.mul_eq_zero_of_app_eq_zero A A' g hg h2 _ _ X.hom X'.hom β hβ) _ hH s₀ D (e.trans hs₀.symm) t ht
  obtain ⟨u, hu⟩ := exists_sec_lbPow_of_pw σ
  have e' : nonzeroLocus (secOfPowPow u) = D := (nonzeroLocus_secOfPowPow u).trans (hu.trans hσ)
  exact ⟨n * k, Nat.mul_pos hn₁ hk, secOfPowPow u, e'.ge (e.ge hz), e' ▸ hD⟩
end GlobalTheory.AmpleThickening
