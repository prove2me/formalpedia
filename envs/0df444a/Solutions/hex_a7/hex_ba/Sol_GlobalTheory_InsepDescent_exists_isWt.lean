-- Prove2me | solution 1 for GlobalTheory.InsepDescent.exists_isWt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T08:41:03.443938+00:00
-- url     : https://prove2.me/submissions/db355d1a-1b86-447e-b276-11261151f228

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
import Theorems.hex_0d.hex_20.Thm_GlobalTheory_AffineThickening_IsCoboundary_add
import Theorems.hex_46.hex_ad.Thm_GlobalTheory_AffineThickening_IsCoboundary_mul
import Theorems.hex_3e.hex_47.Thm_GlobalTheory_AffineThickening_Lifts_add
import Theorems.hex_d1.hex_73.Thm_GlobalTheory_AffineThickening_Lifts_mul
import Theorems.hex_53.hex_37.Thm_GlobalTheory_AffineThickening_Lifts_one
import Theorems.hex_ca.hex_1e.Thm_GlobalTheory_AffineThickening_Lifts_zero
import Theorems.hex_fc.hex_74.Thm_GlobalTheory_TorusQuotientLift_Graded_map_eq
import Theorems.hex_aa.hex_78.Thm_GlobalTheory_TorusQuotientLift_isWt_appLE_of_invariant
import Theorems.hex_84.hex_5b.Thm_GlobalTheory_UU_IsWt_add
import Theorems.hex_32.hex_da.Thm_GlobalTheory_UU_IsWt_mul
import Theorems.hex_a2.hex_06.Thm_GlobalTheory_UU_IsWt_pull
import Theorems.hex_c5.hex_2d.Thm_GlobalTheory_UU_isWt_zero
import Theorems.hex_90.hex_70.Thm_GlobalTheory_restrictPoints_val
import Theorems.hex_2d.hex_43.Thm_ReciprocityTheory_ChartRestriction_G_DVR_NuGe_add
import Theorems.hex_58.hex_fc.Thm_ReciprocityTheory_ChartRestriction_G_DVR_VGe_add
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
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
theorem _root_.solution [IsAffine S] [IsAffine S'] (hF : IsGrpPullback G' G f F) (hi : TorusCompat f F i' i)
    {V : G.left.Opens} (hV : IsAffineOpen V) (h : Graded i V) (h' : Graded i' (F ⁻¹ᵁ V)) {χ : X}
    {u : Γ(G'.left, F ⁻¹ᵁ V)} (hu : IsWt i' _ u χ) {x : G'.left} (hx : x ∈ G'.left.basicOpen u) :
    ∃ a : Γ(G.left, V), IsWt i V a χ ∧ F x ∈ G.left.basicOpen a := by
  by_contra! H
  have hxV : x ∈ F ⁻¹ᵁ V := G'.left.basicOpen_le u hx
  let 𝔪 : Ideal Γ(G'.left, F ⁻¹ᵁ V) :=
    (IsLocalRing.maximalIdeal _).comap (G'.left.presheaf.germ (F ⁻¹ᵁ V) x hxV).hom
  have h𝔪 : ∀ w, w ∈ 𝔪 ↔ x ∉ G'.left.basicOpen w := fun w => (G'.left.mem_basicOpen w x hxV).not.symm
  have po := (isIso_pushoutSection_iff hF.1 (US := ⊤) (UT := ⊤) (UX := V) le_top le_top (UY := F ⁻¹ᵁ V) (by simp)).1
    (isIso_pushoutSection_of_isAffineOpen hF.1 _ _ _ (isAffineOpen_top _) (isAffineOpen_top _) hV)
  have hm := (CommRingCat.closure_range_union_range_eq_top_of_isPushout po).ge (Subring.mem_top u)
  rw [Subring.mem_closure_iff] at hm
  have key : ∃ a : X →₀ Γ(G'.left, F ⁻¹ᵁ V), (∀ ψ, IsWt i' _ (a ψ) ψ) ∧ a χ ∈ 𝔪 ∧ u = a.sum fun _ y => y := by
    clear hu hx
    induction hm using AddSubgroup.closure_induction with
    | mem w hw =>
      have : ∃ a c, IsWt i' _ c 0 ∧ w = (F.appLE V (F ⁻¹ᵁ V) le_rfl).hom a * c := by
        induction hw using Submonoid.closure_induction with
        | mem w hw =>
          rcases hw with ⟨a, rfl⟩ | ⟨c, rfl⟩
          · exact ⟨a, 1, isWt_one, (_root_.mul_one _).symm⟩
          · exact ⟨1, _, isWt_appLE_of_invariant G'.hom (fun Z t g => by rw [Over.w, Over.w]) ⊤ le_top c,
              by rw [map_one, _root_.one_mul]⟩
        | one => exact ⟨1, 1, isWt_one, by simp⟩
        | mul _ _ _ _ h₁ h₂ =>
          obtain ⟨a, c, hc, rfl⟩ := h₁
          obtain ⟨a', c', hc', rfl⟩ := h₂
          exact ⟨a * a', c * c', _root_.add_zero (0 : X) ▸ hc.mul hc', by rw [map_mul]; ring⟩
      obtain ⟨a, c, hc, rfl⟩ := this
      obtain ⟨d, hd, rfl⟩ := h.1 a
      refine ⟨d.mapRange (fun y => (F.appLE V (F ⁻¹ᵁ V) le_rfl).hom y * c) (by simp), fun ψ => ?_, ?_, ?_⟩
      · simpa using ((hd ψ).pull hF hi le_rfl).mul hc
      · refine 𝔪.mul_mem_right _ ((h𝔪 _).2 fun hy => H _ (hd χ) ?_)
        rw [Scheme.basicOpen_appLE] at hy
        exact hy.2
      · rw [Finsupp.sum_mapRange_index fun _ => rfl, map_finsuppSum, Finsupp.sum_mul]
    | zero => exact ⟨0, fun ψ => isWt_zero ψ, 𝔪.zero_mem, by simp⟩
    | add _ _ _ _ h₁ h₂ =>
      obtain ⟨a, ha, hb, rfl⟩ := h₁
      obtain ⟨a', ha', hb', rfl⟩ := h₂
      exact ⟨a + a', fun ψ => (ha ψ).add (ha' ψ), 𝔪.add_mem hb hb',
        (Finsupp.sum_add_index' (fun _ => rfl) fun _ _ _ => rfl).symm⟩
    | neg _ _ h₁ =>
      obtain ⟨a, ha, hb, rfl⟩ := h₁
      exact ⟨-a, fun ψ => (wtSub i' _ ψ).neg_mem (ha ψ), 𝔪.neg_mem hb, by
        rw [Finsupp.sum_neg_index fun _ => rfl, Finsupp.sum_neg]⟩
  obtain ⟨a, ha, hb, rfl⟩ := key
  have e : a χ = a.sum fun _ y => y := h'.map_eq (RingHom.id _) (fun _ _ h => h) ha hu
  exact (h𝔪 _).1 hb (e ▸ hx)
end GlobalTheory.InsepDescent
