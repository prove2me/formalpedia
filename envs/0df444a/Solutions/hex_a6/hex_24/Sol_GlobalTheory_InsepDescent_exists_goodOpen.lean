-- Prove2me | solution 1 for GlobalTheory.InsepDescent.exists_goodOpen
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T15:43:35.659056+00:00
-- url     : https://prove2.me/submissions/4e8f3a25-064a-433c-ae72-e4e234863954

import Mathlib
import Definitions.hex_1c.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_CoveringAndSmoothnessIffOfSeparableSplitting
import Definitions.hex_e5.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_IsMonHomIffOfIsGrpPullback
import Definitions.hex_31.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsSmoothTorusQuotientOfGoodOpenCover
import Definitions.hex_6d.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsFiniteDvrTorusExtensionSpecialFibre
import Definitions.hex_23.hex_80.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsMemCommonChart
import Definitions.hex_30.hex_65.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ESecCompOfIsGrpPullback
import Definitions.hex_f1.hex_87.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_IsPullbackKernelBaseChange
import Definitions.hex_70.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_TorusStableOfSurjective
import Definitions.hex_dd.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_SplitTorusHomProperTrivialLocal
import Definitions.hex_65.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_FlatQuotientIsoOfSameKernel
import Definitions.hex_e5.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_IsAffineHomOfFlatQuotientOfAffineKernel
import Definitions.hex_d6.hex_13.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SemiabelianTorusAfterSeparable
import Theorems.hex_a7.hex_ba.Thm_GlobalTheory_InsepDescent_exists_isWt
import Theorems.hex_f5.hex_55.Thm_GlobalTheory_InsepDescent_stable_basicOpen
import Theorems.hex_46.hex_ad.Thm_GlobalTheory_AffineThickening_IsCoboundary_mul
import Theorems.hex_d1.hex_73.Thm_GlobalTheory_AffineThickening_Lifts_mul
import Theorems.hex_76.hex_b0.Thm_GlobalTheory_AffineThickening_Lifts_res
import Theorems.hex_73.hex_b9.Thm_GlobalTheory_Retract_surjective
import Theorems.hex_2f.hex_a2.Thm_GlobalTheory_TorusQuotientLift_act_comp_q
import Theorems.hex_8c.hex_ef.Thm_GlobalTheory_TorusQuotientLift_exists_affine_unitWts
import Theorems.hex_9e.hex_42.Thm_GlobalTheory_TorusQuotientLift_exists_units_hom
import Theorems.hex_85.hex_69.Thm_GlobalTheory_TorusQuotientLift_unitWts_mono
import Theorems.hex_32.hex_da.Thm_GlobalTheory_UU_IsWt_mul
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_61.hex_07.Thm_GlobalTheory_UU_torus_stable_of_surjective
import Theorems.hex_ac.hex_58.Thm_GlobalTheory_functions_graded_by_weights
import Theorems.hex_e7.hex_5f.Thm_GlobalTheory_isAffine_of_isPullback_of_flat_surjective
import Theorems.hex_90.hex_70.Thm_GlobalTheory_restrictPoints_val
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.restrictPoints_val



set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj TensorProduct
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.SS GlobalTheory.UU GlobalTheory.TorusGrading GlobalTheory.TorusQuotientLift GlobalTheory.SplitTorus
noncomputable section
open GlobalTheory GlobalTheory.InsepDescent
variable {S S' : Scheme.{0}} {f : S' ⟶ S} {X : Type} [AddCommGroup X] {G : Over S} [GrpObj G] {G' : Over S'}
  [GrpObj G'] {F : G'.left ⟶ G.left} {i : splitTorus S X ⟶ G} {i' : splitTorus S' X ⟶ G'}
namespace GlobalTheory.InsepDescent
theorem _root_.solution [IsAffine S] [IsAffine S'] [Flat f] [Surjective f] [LocallyOfFinitePresentation f]
    [UniversallyInjective f] [Module.Free ℤ X] [Module.Finite ℤ X] (hF : IsGrpPullback G' G f F) (Q : TQ G' X)
    [hm : IsMonHom i] (hi : TorusCompat f F Q.i i) (y : G.left) : ∃ W, y ∈ W ∧ GoodOpen i W := by
  classical
  have : Flat F := MorphismProperty.of_isPullback hF.1.flip ‹Flat f›
  have : Surjective F := MorphismProperty.of_isPullback hF.1.flip ‹Surjective f›
  have : LocallyOfFinitePresentation F := MorphismProperty.of_isPullback hF.1.flip ‹LocallyOfFinitePresentation f›
  have : UniversallyInjective F := MorphismProperty.of_isPullback hF.1.flip ‹UniversallyInjective f›
  have := Q.q_affine
  obtain ⟨x, rfl⟩ := F.surjective y
  obtain ⟨U, ⟨hU, hu⟩, hx⟩ := exists_affine_unitWts Q (Q.q.left x)
  let V : G.left.Opens := ⟨F '' (Q.q.left ⁻¹ᵁ U), F.isOpenMap _ (Q.q.left ⁻¹ᵁ U).isOpen⟩
  have e : Q.q.left ⁻¹ᵁ U = F ⁻¹ᵁ V := by
    ext1
    exact (Set.preimage_image_eq _ F.injective).symm
  have hst : (snd (splitTorus S' X) G').left ⁻¹ᵁ Q.q.left ⁻¹ᵁ U ≤
      ((fst (splitTorus S' X) G' ≫ Q.i) * snd (splitTorus S' X) G').left ⁻¹ᵁ Q.q.left ⁻¹ᵁ U := by
    rw [← Scheme.Hom.comp_preimage, ← Scheme.Hom.comp_preimage, ← Over.comp_left, ← Over.comp_left, act_comp_q]
  have hA := hU.preimage Q.q.left
  have hx' : x ∈ Q.q.left ⁻¹ᵁ U := hx
  rw [e] at hu hst hA hx'
  have hV : IsAffineOpen V :=
    have : IsAffine (F ⁻¹ᵁ V).toScheme := hA
    isAffine_of_isPullback_of_flat_surjective ((isPullback_morphismRestrict F V).paste_vert hF.1)
  have hs := torus_stable_of_surjective f X G G' F hF Q.i i hi V hst
  have ex : ∀ χ, ∃ a : Γ(G.left, V), IsWt i V a χ ∧ F x ∈ G.left.basicOpen a := fun χ => by
    obtain ⟨u, hu⟩ := hu χ
    exact exists_isWt hF hi hV (functions_graded_by_weights S G X i hm V hV hs)
      (functions_graded_by_weights S' G' X Q.i Q.i_hom _ hA hst) hu
      (by rw [G'.left.basicOpen_of_isUnit u.isUnit]; exact hx')
  choose a ha hxa using ex
  have fin : ∀ s : Finset X, ∃ (c : Γ(G.left, V)) (ψ : X), IsWt i V c ψ ∧ F x ∈ G.left.basicOpen c ∧
      ∀ χ ∈ s, G.left.basicOpen c ≤ G.left.basicOpen (a χ) := fun s => by
    induction s using Finset.induction_on with
    | empty => exact ⟨a 0, 0, ha 0, hxa 0, by simp⟩
    | insert χ s _ ih =>
      obtain ⟨c, ψ, h₁, h₂, h₃⟩ := ih
      refine ⟨a χ * c, _, (ha χ).mul h₁, ?_, fun φ hφ => ?_⟩
      · rw [Scheme.basicOpen_mul]; exact ⟨hxa χ, h₂⟩
      · rw [Scheme.basicOpen_mul]
        rcases Finset.mem_insert.1 hφ with rfl | hφ
        · exact inf_le_left
        · exact inf_le_right.trans (h₃ φ hφ)
  obtain ⟨s, hspan⟩ := (Module.finite_def.1 ‹Module.Finite ℤ X›)
  obtain ⟨c, ψ, h₁, h₂, h₃⟩ := fin s
  refine ⟨_, h₂, hV.basicOpen c, stable_basicOpen hs h₁, exists_units_hom fun χ => ?_⟩
  have hle : Submodule.span ℤ (s : Set X) ≤ (unitWts i (G.left.basicOpen c)).toIntSubmodule :=
    Submodule.span_le.2 fun φ hφ => unitWts_mono (h₃ φ hφ)
      ⟨(RingedSpace.isUnit_res_basicOpen G.left.toRingedSpace (a φ)).unit, (ha φ).res (G.left.basicOpen_le _)⟩
  exact hle (hspan.ge Submodule.mem_top)
end GlobalTheory.InsepDescent
