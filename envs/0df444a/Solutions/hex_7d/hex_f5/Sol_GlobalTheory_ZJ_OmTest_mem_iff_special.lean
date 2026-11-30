-- Prove2me | solution 1 for GlobalTheory.ZJ.OmTest.mem_iff_special
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T07:29:24.166011+00:00
-- url     : https://prove2.me/submissions/8e2d6337-73ff-414f-ad10-3a0c567d2d94

import Mathlib
import Definitions.hex_1e.hex_4c.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_IsNormalSchemeSp
import Definitions.hex_08.hex_41.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_CompanionTheory
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_46.hex_90.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_DivCalc
import Definitions.hex_3b.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_AbelianSchemeProperClosureDataBasicProperties
import Definitions.hex_9e.hex_db.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_IsMaximalComapMaximalIdealOO
import Definitions.hex_c2.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsDiscreteValuationRingStalkGeneric
import Definitions.hex_21.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_IsIntegralOfSmoothFieldOfConnectedSpace
import Definitions.hex_f2.hex_19.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_FormallyUnramifiedOfTangentMapInjective
import Definitions.hex_65.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_BaseChangeTestOfSurjectiveMulAbelianVariety
import Theorems.hex_ee.hex_5f.Thm_GlobalTheory_ZJ_OmTest_isUnit_gs_iff
import Theorems.hex_14.hex_50.Thm_GlobalTheory_ZJ_OmTest_mem_nonzeroLocus_iff
import Theorems.hex_18.hex_4b.Thm_GlobalTheory_ZJ_OmTest_dvd_of_generic
import Theorems.hex_4f.hex_7f.Thm_GlobalTheory_ZJ_OmTest_isClosed_closedPoint
import Theorems.hex_be.hex_71.Thm_GlobalTheory_ZJ_OmTest_associated_generic
import Theorems.hex_35.hex_a4.Thm_GlobalTheory_DvrModel_notMem_basicOpen_iff
import Theorems.hex_27.hex_25.Thm_GlobalTheory_DvrModel_notMem_basicOpen_iff_specializes
import Theorems.hex_bf.hex_27.Thm_GlobalTheory_ZJ_Core_Test_isSemiAbelian
import Theorems.hex_12.hex_2e.Thm_GlobalTheory_grpObj_geometricallyIntegral_of_smooth
import Theorems.hex_b8.hex_93.Thm_GlobalTheory_isIntegral_of_geometricallyIntegral
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_20.hex_83.Thm_ReciprocityTheory_AnForm_R_exists_chart
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_78.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_chart
import Theorems.hex_19.hex_9f.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gs_appLE
import Theorems.hex_63.hex_89.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_exists_chart


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.ZJ
open GlobalTheory GlobalTheory.ZJ GlobalTheory.ZJ.OmTest
open TopologicalSpace
variable {C : Core} (T : C.Theta) {p : ℕ} [Fact p.Prime] {y : Sp (OO p) ⟶ C.Z} (τ : C.Test y) (E : T.Ext τ)
namespace GlobalTheory.ZJ.OmTest
theorem _root_.solution (h : IsPullback τ.f τ.H.hom C.GG.hom τ.y₀)
    (hN : Function.Surjective (ReciprocityTheory.ChartRestriction.G.Semi.mulN τ.H T.m).left) (x : τ.H.left)
    (hx : τ.H.hom x = IsLocalRing.closedPoint τ.V) :
    τ.f x ∈ Out.nonzeroLocus T.s ↔ (ReciprocityTheory.ChartRestriction.G.Semi.mulN τ.H T.m).left x ∈ Out.nonzeroLocus E.θ := by
  have hG := τ.isSemiAbelian
  have := hG.smooth
  have := hG.geomConnected
  have := grpObj_geometricallyIntegral_of_smooth _ τ.H
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible τ.V
  have hK := IsPullback.of_hasPullback τ.H.hom (Out.jK τ.V)
  have hs := IsPullback.of_hasPullback τ.H.hom (Spec.map (CommRingCat.ofHom (IsLocalRing.residue τ.V)))
  have := DvrModel.isIntegral_of_geometricallyIntegral hK
  have := DvrModel.isIntegral_of_geometricallyIntegral hs
  have sp := fun x' (hx' : τ.H.hom x' = IsLocalRing.closedPoint τ.V) =>
    (DvrModel.notMem_basicOpen_iff_specializes hϖ hs x').1 ((DvrModel.notMem_basicOpen_iff τ.H.hom hϖ x').2 hx')
  set ξ := pullback.fst τ.H.hom (Spec.map (CommRingCat.ofHom (IsLocalRing.residue τ.V))) (genericPoint _) with hξ
  set N := (ReciprocityTheory.ChartRestriction.G.Semi.mulN τ.H T.m).left with hN'
  obtain ⟨i, hi⟩ := exists_chart T.isLB (τ.f x)
  obtain ⟨k, hk⟩ := exists_chart E.L.isLB (N x)
  let U : τ.H.left.Opens := τ.f ⁻¹ᵁ T.O₁.U i ⊓ N ⁻¹ᵁ E.L.L.U k
  have hxU : x ∈ U := ⟨hi, hk⟩
  have hξU : ξ ∈ U := (sp x hx).mem_open U.isOpen hxU
  let a : Γ(τ.H.left, U) := (τ.f.appLE _ U inf_le_left).hom (T.s.f i)
  let b : Γ(τ.H.left, U) := (N.appLE _ U inf_le_right).hom (E.θ.f k)
  have ha : ξ ∈ τ.H.left.basicOpen a := by
    obtain ⟨x₀, hx₀, e₀⟩ := T.s_ne _ (isClosed_closedPoint τ)
    obtain ⟨x₁, e₁, e₁'⟩ := Scheme.exists_preimage_of_isPullback h x₀ _ e₀
    have m : ξ ∈ τ.f ⁻¹ᵁ Out.nonzeroLocus T.s :=
      (sp x₁ e₁').mem_open (τ.f ⁻¹ᵁ Out.nonzeroLocus T.s).isOpen (show τ.f x₁ ∈ _ by rw [e₁]; exact hx₀)
    refine (isUnit_gs_iff (𝟙 _) ξ U hξU a).1 ?_
    rw [gs_appLE τ.f _ U inf_le_left (𝟙 _) ξ hξU, Category.id_comp]
    exact (mem_nonzeroLocus_iff T.s τ.f ξ hξU.1).1 m
  have hb : ξ ∈ τ.H.left.basicOpen b := by
    obtain ⟨x₀, hx₀, e₀⟩ := E.θ_ne
    obtain ⟨x₁, rfl⟩ := hN x₀
    have e₁ : τ.H.hom x₁ = IsLocalRing.closedPoint τ.V :=
      (congrArg (fun g => g x₁) (Over.w (ReciprocityTheory.ChartRestriction.G.Semi.mulN τ.H T.m))).symm.trans e₀
    have m : ξ ∈ N ⁻¹ᵁ Out.nonzeroLocus E.θ := (sp x₁ e₁).mem_open (N ⁻¹ᵁ Out.nonzeroLocus E.θ).isOpen hx₀
    refine (isUnit_gs_iff (𝟙 _) ξ U hξU b).1 ?_
    rw [gs_appLE N _ U inf_le_right (𝟙 _) ξ hξU, Category.id_comp]
    exact (mem_nonzeroLocus_iff E.θ N ξ hξU.2).1 m
  have as : ∀ z, pullback.fst τ.H.hom (Out.jK τ.V) z ∈ U →
      Associated (gs (pullback.fst τ.H.hom (Out.jK τ.V)) z U a) (gs (pullback.fst τ.H.hom (Out.jK τ.V)) z U b) :=
    fun z hz => by
      rw [gs_appLE τ.f _ U inf_le_left _ z hz, gs_appLE N _ U inf_le_right _ z hz]
      exact associated_generic T τ E z i k hz.1 hz.2
  have d₁ := dvd_of_generic hK hs a b hxU hx hb fun z hz => (as z hz).symm.dvd
  have d₂ := dvd_of_generic hK hs b a hxU hx ha fun z hz => (as z hz).dvd
  rw [gs_appLE τ.f _ U inf_le_left (𝟙 _) x hxU, gs_appLE N _ U inf_le_right (𝟙 _) x hxU, Category.id_comp,
    Category.id_comp] at d₁ d₂
  rw [mem_nonzeroLocus_iff T.s τ.f x hi, mem_nonzeroLocus_iff E.θ N x hk]
  exact ⟨isUnit_of_dvd_unit d₁, isUnit_of_dvd_unit d₂⟩
end GlobalTheory.ZJ.OmTest
