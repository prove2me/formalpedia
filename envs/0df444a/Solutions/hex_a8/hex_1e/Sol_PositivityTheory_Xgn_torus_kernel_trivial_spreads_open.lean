-- Prove2me | solution 1 for PositivityTheory.Xgn.torus_kernel_trivial_spreads_open
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T14:14:23.415168+00:00
-- url     : https://prove2.me/submissions/990ff009-1213-4ec9-9302-2e9bc6465a0e

import Mathlib
import Definitions.hex_f1.hex_68.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_SlopeBoundSt
import Definitions.hex_61.hex_9e.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_ArchBetween
import Definitions.hex_5c.hex_cc.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_BdryChart
import Definitions.hex_33.hex_ea.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_ClopenCondOnto
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_f8.hex_01.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_BlowupProjections_BlowupProjStatement
import Definitions.hex_f2.hex_e2.Def_Development_AbelianVarietyTheory_PublishedTheorems_SemiabelianTori_GeometricallyConnectedSplitTorusAff
import Definitions.hex_da.hex_78.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_GenericExistsUniqueOActOfIsGrpPullback
import Definitions.hex_ad.hex_a9.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_TorusKernelTrivialSpreadsOpen
import Theorems.hex_8f.hex_10.Thm_PositivityTheory_Xgn_TorusKernelSpreading_one_left
import Theorems.hex_b8.hex_d3.Thm_PositivityTheory_Xgn_TorusKernelSpreading_cv_comp
import Theorems.hex_12.hex_85.Thm_PositivityTheory_Xgn_TorusKernelSpreading_ext_of_span
import Theorems.hex_39.hex_c1.Thm_PositivityTheory_Xgn_TorusKernelSpreading_exists_univ
import Theorems.hex_bf.hex_15.Thm_PositivityTheory_Xgn_TorusKernelSpreading_exists_factor
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
import Theorems.hex_c6.hex_74.Thm_P2M_UpperTheory_Reformulated_B_CardEmbeddingsRestrict_card_embeddings_restrict__3e5c16d106ca
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul



set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField TensorProduct Filter Topology Matrix
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar
open scoped CategoryTheory.Obj
open PositivityTheory.Xgn.TorusKernelSpreading
namespace PositivityTheory.Xgn
theorem _root_.solution : ∀ (Z' : Scheme.{0}) [IsIntegral Z'] (G : Over Z') [GrpObj G] [IsSeparated G.hom] (X : Type) [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X] (u : splitTorus Z' X ⟶ G) [IsMonHom u] (L' : Type) [Field L'] (j : Sp L' ⟶ Z'), GlobalTheory.IsGenericPointHom j → (∀ (A : Type) [CommRing A] (g : L' →+* A) (t : Over.mk (spMap g ≫ j) ⟶ splitTorus Z' X), t ≫ u = 1 → t = 1) → ∃ V : Z'.Opens, (V : Set Z').Nonempty ∧ ∀ (A : Type) [CommRing A] (a : Sp A ⟶ Z'), ⊤ ≤ a ⁻¹ᵁ V → ∀ t : Over.mk a ⟶ splitTorus Z' X, t ≫ u = 1 → t = 1 := by
  intro Z' _ G _ _ X _ _ _ u _ L' _ j hj H
  classical
  obtain ⟨x₀⟩ : Nonempty Z' := inferInstance
  obtain ⟨_, ⟨W, hW, rfl⟩, hx₀, -⟩ := Z'.isBasis_affineOpens.exists_subset_of_mem_open
    (Set.mem_univ x₀) isOpen_univ
  have : Nonempty W := ⟨⟨x₀, hx₀⟩⟩
  let w : Sp Γ(Z', W) ⟶ Z' := hW.fromSpec
  have : IsOpenImmersion w := IsAffineOpen.isOpenImmersion_fromSpec hW
  obtain ⟨C, _, ψ, t₀, ht₁, ht₂, huniv⟩ := exists_univ G u w
  obtain ⟨s, hs⟩ := Module.Finite.fg_top (R := ℤ) (M := X)
  let o : Sp C ⟶ (splitTorus Z' X).left := spMap ψ ≫ w ≫ (η[splitTorus Z' X]).left
  let M : Submonoid C := (nonZeroDivisors Γ(Z', W)).map ψ
  have hsp : ∀ {A B D : Type} [CommRing A] [CommRing B] [CommRing D] (f : A →+* B) (g : B →+* D),
      spMap (g.comp f) = spMap g ≫ spMap f := fun f g => Spec.map_comp (CommRingCat.ofHom f) (CommRingCat.ofHom g)
  have hloc : spMap (algebraMap C (Localization M)) ≫ t₀ = spMap (algebraMap C (Localization M)) ≫ o := by
    obtain ⟨g, hg⟩ := exists_factor hj hW ((algebraMap C (Localization M)).comp ψ)
      (fun y => IsLocalization.map_units (Localization M) (⟨ψ y, y, y.2, rfl⟩ : M))
    rw [hsp, Category.assoc] at hg
    have h1 := H (Localization M) g (Over.homMk (spMap (algebraMap C (Localization M)) ≫ t₀) (by
      change (_ ≫ t₀) ≫ _ = spMap g ≫ j
      rw [hg, Category.assoc, ht₁])) (by
      apply Over.OverMorphism.ext
      rw [one_left]
      change (_ ≫ t₀) ≫ u.left = (spMap g ≫ j) ≫ _
      rw [hg]
      simp only [Category.assoc, ht₂, w])
    have h2 := congrArg (·.left) h1
    simp only [one_left, hg] at h2
    simpa only [o, w, Category.assoc, Over.homMk_left] using h2
  have hr : ∀ x : X, ∃ r : Γ(Z', W), r ≠ 0 ∧
      ψ r * cv t₀ (AddMonoidAlgebra.single x 1) = ψ r * cv o (AddMonoidAlgebra.single x 1) := by
    intro x
    have h1 := RingHom.congr_fun (congrArg cv hloc) (AddMonoidAlgebra.single x 1)
    rw [cv_comp, cv_comp] at h1
    obtain ⟨⟨_, r, hr, rfl⟩, hc⟩ := (IsLocalization.eq_iff_exists M (Localization M)).1 h1
    exact ⟨r, nonZeroDivisors.ne_zero hr, hc⟩
  choose r hr0 hr using hr
  let p : Γ(Z', W) := ∏ x ∈ s, r x
  have hp : p ≠ 0 := Finset.prod_ne_zero_iff.2 fun x _ => hr0 x
  let D : (Sp Γ(Z', W)).Opens := PrimeSpectrum.basicOpen p
  refine ⟨w ''ᵁ D, ⟨w (⊥ : PrimeSpectrum Γ(Z', W)), (⊥ : PrimeSpectrum Γ(Z', W)), hp, rfl⟩, ?_⟩
  intro A _ a ha t ht
  have hrange : Set.range a ⊆ Set.range w := by
    rintro _ ⟨y, rfl⟩
    obtain ⟨z, -, hz⟩ : a y ∈ w ''ᵁ D := ha (Set.mem_univ y)
    exact ⟨z, hz⟩
  let l := IsOpenImmersion.lift w a hrange
  have hl : l ≫ w = a := IsOpenImmersion.lift_fac _ _ _
  let h : Γ(Z', W) →+* A := (Spec.preimage l).hom
  have hh : spMap h = l := Spec.map_preimage l
  have hunit : IsUnit (h p) := by
    by_contra hn
    obtain ⟨m, hm, hmem⟩ := exists_max_ideal_of_mem_nonunits hn
    let y : Sp A := (⟨m, hm.isPrime⟩ : PrimeSpectrum A)
    obtain ⟨z, hzD, hz⟩ : a y ∈ w ''ᵁ D := ha (Set.mem_univ y)
    rw [← hl, Scheme.Hom.comp_apply] at hz
    have hz' : z = spMap h y := by rw [hh]; exact w.isOpenEmbedding.injective hz
    subst hz'
    exact hzD hmem
  have ha' : a = spMap h ≫ w := by rw [hh, hl]
  have htu : t.left ≫ u.left = spMap h ≫ w ≫ (η[G]).left := by
    have := congrArg (·.left) ht
    simp only [one_left, Over.comp_left] at this
    rw [this, ← Category.assoc, ← ha']
  obtain ⟨k, hk₁, hk₂⟩ := huniv A h t.left htu
  apply Over.OverMorphism.ext
  have ho : (1 : Over.mk a ⟶ splitTorus Z' X).left = spMap k ≫ o := by
    rw [one_left, ha', ← hk₁, hsp]
    simp only [o, Category.assoc]
  refine ext_of_span (A := A) _ _ ((Over.w t).trans (Over.w _).symm) s hs fun x hx => ?_
  have hux : IsUnit (k (ψ (r x))) := by
    have : k (ψ (r x)) = h (r x) := RingHom.congr_fun hk₁ _
    rw [this]
    exact isUnit_of_dvd_unit (map_dvd h (Finset.dvd_prod_of_mem r hx)) hunit
  have e1 := congrArg k (hr x)
  rw [map_mul, map_mul] at e1
  have e2 := hux.mul_left_cancel e1
  have e3 : cv (A := A) t.left = k.comp (cv t₀) := by rw [← cv_comp, hk₂]
  have e4 : cv (A := A) (1 : Over.mk a ⟶ splitTorus Z' X).left = k.comp (cv o) := by rw [← cv_comp, ← ho]
  rw [e3, e4]
  exact e2
end PositivityTheory.Xgn
