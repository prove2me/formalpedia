-- Prove2me | solution 1 for FunctorialResolution.EmbeddedResolution.comap_strictTransform_eq_strictTransform_of_comp_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T22:49:41.428759+00:00
-- url     : https://prove2.me/submissions/481d0d68-a105-496f-a3f0-deb2fa546610

import Mathlib
import Definitions.hex_08.hex_c9.Def_Development_ResolutionOfSingularities_Foundations_Blowup_BlowupProperties
import Definitions.hex_4d.hex_55.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IteratedBlowups_ClopenRestriction
import Definitions.hex_f8.hex_36.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IteratedBlowups_Saturation
import Definitions.hex_95.hex_22.Def_Development_ResolutionOfSingularities_Foundations_Blowup_StrictTransform
import Definitions.hex_ec.hex_c3.Def_Development_ResolutionOfSingularities_EmbeddedResolution_StrictTransformCharts_BlowupChart
import Definitions.hex_1a.hex_ad.Def_Development_ResolutionOfSingularities_EmbeddedResolution_StrictTransformCharts_BlowupClosedSubscheme
import Definitions.hex_95.hex_01.Def_Development_ResolutionOfSingularities_EmbeddedResolution_StrictTransformCharts_CoordinateDivisorBlowup
import Definitions.hex_3e.hex_22.Def_Development_ResolutionOfSingularities_EmbeddedResolution_StrictTransformCharts_CoordinateBlowupChart
import Definitions.hex_ad.hex_5e.Def_Development_ResolutionOfSingularities_EmbeddedResolution_StrictTransformCharts_StrictTransformChart
import Definitions.hex_e9.hex_50.Def_Development_ResolutionOfSingularities_EmbeddedResolution_StrictTransformCharts_StrictNormalCrossingsBlowup
import Definitions.hex_d2.hex_26.Def_Development_ResolutionOfSingularities_EmbeddedResolution_EtaleCoordinates_CoordinateDivisorSmoothness
import Definitions.hex_2f.hex_1c.Def_Development_ResolutionOfSingularities_EmbeddedResolution_EtaleCoordinates_ChartRing
import Definitions.hex_6a.hex_81.Def_Development_ResolutionOfSingularities_EmbeddedResolution_EtaleCoordinates_CoordinateSubscheme
import Definitions.hex_59.hex_01.Def_Development_ResolutionOfSingularities_EmbeddedResolution_EtaleCoordinates_StrictNormalCrossings
import Definitions.hex_05.hex_63.Def_Development_ResolutionOfSingularities_Foundations_Schemes_IdealSheafData
import Definitions.hex_d0.hex_78.Def_Development_ResolutionOfSingularities_Foundations_BlowupUniversalProperty
import Definitions.hex_88.hex_bf.Def_Development_ResolutionOfSingularities_EmbeddedResolution_ResolutionOfSingularities
import Definitions.hex_28.hex_c7.Def_Development_ResolutionOfSingularities_EmbeddedResolution_StrictTransformCharts_StrictTransformSubscheme
import Theorems.hex_7d.hex_cb.Thm_FunctorialResolution_EmbeddedResolution_isLocallyNoetherian_subscheme
import Theorems.hex_f3.hex_39.Thm_FunctorialResolution_EmbeddedResolution_notMem_support_of_restrictIdeal_eq_top
import Theorems.hex_ea.hex_6b.Thm_FunctorialResolution_EmbeddedResolution_eq_of_locally_restrictIdeal_eq
import Theorems.hex_c7.hex_67.Thm_FunctorialResolution_EmbeddedResolution_mem_of_restrictIdeal_eq_coordIdeal_of_le
import Theorems.hex_d3.hex_80.Thm_Derivation_liftToLocalization_algebraMap
import Theorems.hex_02.hex_df.Thm_Derivation_mapToLocalization_algebraMap
import Theorems.hex_97.hex_b1.Thm_FunctorialResolution_Blowup_IsBlowupAlongIdealSheaf_restrict
import Theorems.hex_e4.hex_c9.Thm_FunctorialResolution_Blowup_reesDegreeZeroEquiv_apply
import Theorems.hex_81.hex_0b.Thm_FunctorialResolution_EmbeddedResolution_BlowupChart_exists_isAffineOpen_mem_le_domain
import Theorems.hex_f0.hex_e6.Thm_FunctorialResolution_EmbeddedResolution_BlowupChart_restrictIdeal_strictTransform_coordIdeal
import Theorems.hex_f5.hex_1a.Thm_FunctorialResolution_EmbeddedResolution_BlowupChart_restrictIdeal_strictTransform_of_eq_top
import Theorems.hex_8a.hex_c1.Thm_FunctorialResolution_EmbeddedResolution_BlowupChart_restrictIdeal_strictTransform_of_mem_of_ne
import Theorems.hex_06.hex_bf.Thm_FunctorialResolution_EmbeddedResolution_BlowupChart_restrictToStrictTransform_chart_map
import Theorems.hex_d5.hex_03.Thm_FunctorialResolution_EmbeddedResolution_BlowupChart_restrictToStrictTransform_domain
import Theorems.hex_3e.hex_0b.Thm_FunctorialResolution_EmbeddedResolution_EtaleChart_coordIdeal_eq_comap_coordSubspaceIdeal
import Theorems.hex_60.hex_82.Thm_FunctorialResolution_EmbeddedResolution_EtaleChart_coordRingHom_X
import Theorems.hex_f4.hex_b7.Thm_FunctorialResolution_EmbeddedResolution_EtaleChart_ofCoords_map
import Theorems.hex_18.hex_f6.Thm_FunctorialResolution_EmbeddedResolution_EtaleChart_restrictOpens_map
import Theorems.hex_73.hex_44.Thm_FunctorialResolution_EmbeddedResolution_EtaleChart_restrictToSubscheme_coordIdeal_singleton
import Theorems.hex_5d.hex_6a.Thm_FunctorialResolution_EmbeddedResolution_EtaleCoordinates_basisDerivation_apply
import Theorems.hex_a6.hex_f7.Thm_FunctorialResolution_EmbeddedResolution_coordBlowupSubstMap_appTop_coord
import Theorems.hex_80.hex_8f.Thm_FunctorialResolution_EmbeddedResolution_coordBlowupSubstMap_comp_affineSpaceFinToSpec
import Theorems.hex_af.hex_48.Thm_FunctorialResolution_EmbeddedResolution_coordVectorInl_inl
import Theorems.hex_1a.hex_80.Thm_FunctorialResolution_EmbeddedResolution_coordVectorInl_inr
import Theorems.hex_5b.hex_9a.Thm_FunctorialResolution_EmbeddedResolution_coordVectorInr_inl
import Theorems.hex_a3.hex_3a.Thm_FunctorialResolution_EmbeddedResolution_coordVectorInr_inr
import Theorems.hex_5f.hex_d0.Thm_FunctorialResolution_EmbeddedResolution_derivIdealSheafIterate_ideal
import Theorems.hex_86.hex_e6.Thm_FunctorialResolution_EmbeddedResolution_derivIdealSheafIterate_zero
import Theorems.hex_65.hex_b1.Thm_FunctorialResolution_EmbeddedResolution_derivIdealSheaf_ideal
import Theorems.hex_9d.hex_fc.Thm_FunctorialResolution_EmbeddedResolution_exists_mem_domain_blowupChart_of_isBlowupAlongIdealSheaf
import Theorems.hex_1d.hex_b2.Thm_FunctorialResolution_EmbeddedResolution_mem_complEmbPreimage_of_complOrderEmb_eq
import Theorems.hex_46.hex_a4.Thm_FunctorialResolution_EmbeddedResolution_pullbackCoord_def
import Theorems.hex_00.hex_2f.Thm_FunctorialResolution_EmbeddedResolution_restrictIdeal_comap_eq_comap_resLE_restrictIdeal
import Theorems.hex_d8.hex_d4.Thm_FunctorialResolution_EmbeddedResolution_restrictIdeal_eq_restrict_coordIdeal_of_le
import Theorems.hex_1e.hex_ff.Thm_FunctorialResolution_EmbeddedResolution_restrictIdeal_eq_top_of_le
import Theorems.hex_e8.hex_58.Thm_FunctorialResolution_EmbeddedResolution_restrictIdeal_strictTransform_eq_comap_of_notMem_support
import Theorems.hex_7c.hex_a2.Thm_P2M_FunctorialResolution_EmbeddedResolution_BlowupChart_strictTransform_subscheme__preimage_domain_eq_bot_9af3b82ff145
import Theorems.hex_4c.hex_30.Thm_P2M_FunctorialResolution_EmbeddedResolution_restrictIdeal_comap_subscheme__eq_coordIdeal_1f99ad15a32a
import Theorems.hex_28.hex_c2.Thm_P2M_FunctorialResolution_EmbeddedResolution_restrictIdeal_comap_subscheme__eq_top_6abe0cb72e4b
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Derivation.liftToLocalization_algebraMap
attribute [local simp] Derivation.mapToLocalization_algebraMap
attribute [local simp] FunctorialResolution.Blowup.reesDegreeZeroEquiv_apply
attribute [local simp] FunctorialResolution.EmbeddedResolution.BlowupChart.restrictToStrictTransform_domain
attribute [local simp] FunctorialResolution.EmbeddedResolution.EtaleChart.coordRingHom_X
attribute [local simp] FunctorialResolution.EmbeddedResolution.EtaleChart.ofCoords_map
attribute [local simp] FunctorialResolution.EmbeddedResolution.EtaleChart.restrictOpens_map
attribute [local simp] FunctorialResolution.EmbeddedResolution.EtaleCoordinates.basisDerivation_apply
attribute [local simp] FunctorialResolution.EmbeddedResolution.coordBlowupSubstMap_appTop_coord
attribute [local simp] FunctorialResolution.EmbeddedResolution.coordBlowupSubstMap_comp_affineSpaceFinToSpec
attribute [local simp] FunctorialResolution.EmbeddedResolution.coordVectorInl_inl
attribute [local simp] FunctorialResolution.EmbeddedResolution.coordVectorInl_inr
attribute [local simp] FunctorialResolution.EmbeddedResolution.coordVectorInr_inl
attribute [local simp] FunctorialResolution.EmbeddedResolution.coordVectorInr_inr
attribute [local simp] FunctorialResolution.EmbeddedResolution.derivIdealSheafIterate_ideal
attribute [local simp] FunctorialResolution.EmbeddedResolution.derivIdealSheafIterate_zero
attribute [local simp] FunctorialResolution.EmbeddedResolution.derivIdealSheaf_ideal
attribute [local simp] FunctorialResolution.EmbeddedResolution.pullbackCoord_def


section
universe u
open CategoryTheory AlgebraicGeometry TopologicalSpace
noncomputable section
namespace FunctorialResolution.EmbeddedResolution
private theorem subschemeι_base_mem_support {X : Scheme.{u}} (I : X.IdealSheafData)
    (x : I.subscheme) : I.subschemeι.base x ∈ (I.support : Set X) := by
  rw [← AlgebraicGeometry.Scheme.IdealSheafData.range_subschemeι]
  exact Set.mem_range_self x
private theorem coordIdeal_eq_of_map_eq {X : Scheme.{u}} {k : Type u} [Field k]
    {p₁ p₂ : X ⟶ Spec (CommRingCat.of k)} {U : X.Opens} {m : ℕ}
    (c₁ : EtaleChart p₁ U m) (c₂ : EtaleChart p₂ U m) (h : c₁.map = c₂.map) (T : Finset (Fin m)) :
    c₁.coordIdeal T = c₂.coordIdeal T := by
  rw [EtaleChart.coordIdeal_eq_comap_coordSubspaceIdeal, EtaleChart.coordIdeal_eq_comap_coordSubspaceIdeal]
  exact congrArg (fun f => (coordSubspaceIdeal k m T).comap f) h
private theorem exists_etaleChart_of_hasStrictNormalCrossingsWith {X : Scheme.{u}} {k : Type u} [Field k]
    (p : X ⟶ Spec (CommRingCat.of k)) (Z H : X.IdealSheafData) (E : List X.IdealSheafData)
    (hsnc : HasStrictNormalCrossingsWith p Z (H :: E)) (D : X.IdealSheafData) (hD : D ∈ E) (y : X)
    (hy : y ∈ Z.support) :
    ∃ (U : X.Opens) (_ : y ∈ U) (_ : IsAffineOpen U) (m : ℕ) (c : EtaleChart p U m)
      (S : Finset (Fin m)) (_ : restrictIdeal Z U = c.coordIdeal S),
      restrictIdeal H U = ⊤ ∨ ∃ a : Fin m, restrictIdeal H U = c.coordIdeal {a} ∧
        (restrictIdeal D U = ⊤ ∨ ∃ b : Fin m, b ≠ a ∧ restrictIdeal D U = c.coordIdeal {b}) := by
  obtain ⟨U, hyU, m, c, av, S, hinj, hnone, hsome, hZ⟩ := hsnc y hy
  obtain ⟨i, hi, hEi⟩ : ∃ (i : ℕ) (h : i < E.length), E[i] = D := List.mem_iff_getElem.mp hD
  have hlt0 : 0 < (H :: E).length := by rw [List.length_cons]; omega
  have hlti : i + 1 < (H :: E).length := by rw [List.length_cons]; omega
  have hH0 : ∀ t : Fin m, av 0 = some t → restrictIdeal H U = c.coordIdeal {t} := by
    intro t ht
    have h := hsome 0 hlt0 t ht
    rw [List.getElem_cons_zero] at h
    exact h
  have hHn : av 0 = none → restrictIdeal H U = ⊤ := by
    intro ht
    have h := hnone 0 hlt0 ht
    rw [List.getElem_cons_zero] at h
    exact h
  have hD0 : ∀ t : Fin m, av (i + 1) = some t → restrictIdeal D U = c.coordIdeal {t} := by
    intro t ht
    have h := hsome (i + 1) hlti t ht
    simp only [List.getElem_cons_succ] at h
    rw [hEi] at h
    exact h
  have hDn : av (i + 1) = none → restrictIdeal D U = ⊤ := by
    intro ht
    have h := hnone (i + 1) hlti ht
    simp only [List.getElem_cons_succ] at h
    rw [hEi] at h
    exact h
  obtain ⟨V, hVaff, hyV, hVle⟩ := AlgebraicGeometry.exists_isAffineOpen_mem_and_subset hyU
  refine ⟨V, hyV, hVaff, m, c.restrict hVle, S,
    restrictIdeal_eq_restrict_coordIdeal_of_le hVle c Z S hZ, ?_⟩
  cases h0 : av 0 with
  | none => exact Or.inl (restrictIdeal_eq_top_of_le H hVle (hHn h0))
  | some t =>
      refine Or.inr ⟨t, restrictIdeal_eq_restrict_coordIdeal_of_le hVle c H {t} (hH0 t h0), ?_⟩
      cases h1 : av (i + 1) with
      | none => exact Or.inl (restrictIdeal_eq_top_of_le D hVle (hDn h1))
      | some t' =>
          refine Or.inr ⟨t', ?_, restrictIdeal_eq_restrict_coordIdeal_of_le hVle c D {t'} (hD0 t' h1)⟩
          intro htt
          subst htt
          have hz := hinj 0 hlt0 (i + 1) hlti t' h0 h1
          omega
private theorem false_of_mem_preimage_of_restrictIdeal_eq_top {X X₁ : Scheme.{u}} {k : Type u}
    [Field k] {p : X ⟶ Spec (CommRingCat.of k)} (π : X₁ ⟶ X)
    (Z H : X.IdealSheafData) (hπ : Blowup.IsBlowupAlongIdealSheaf π Z)
    {U : X.Opens} {m : ℕ} (c : EtaleChart p U m) {S : Finset (Fin m)}
    (hZ : restrictIdeal Z U = c.coordIdeal S) (hHtop : restrictIdeal H U = ⊤)
    (x : (Blowup.strictTransform π Z H).subscheme)
    (hxU : (Blowup.strictTransform π Z H).subschemeι.base x ∈ π ⁻¹ᵁ U) : False := by
  obtain ⟨s, hs, hmem⟩ := exists_mem_domain_blowupChart_of_isBlowupAlongIdealSheaf π c S hπ hZ
    ((Blowup.strictTransform π Z H).subschemeι.base x) hxU
  have htop : restrictIdeal (Blowup.strictTransform π Z H)
      (blowupChartOfIsBlowup π c S hπ hZ s hs).domain = ⊤ :=
    (blowupChartOfIsBlowup π c S hπ hZ s hs).restrictIdeal_strictTransform_of_eq_top Z H hHtop
  exact notMem_support_of_restrictIdeal_eq_top (Blowup.strictTransform π Z H)
    (blowupChartOfIsBlowup π c S hπ hZ s hs).domain
    ((Blowup.strictTransform π Z H).subschemeι.base x) hmem htop
    (subschemeι_base_mem_support (Blowup.strictTransform π Z H) x)
private theorem exists_restrictIdeal_eq_of_notMem_support {X X₁ : Scheme.{u}} (π : X₁ ⟶ X)
    [IsLocallyNoetherian X₁] (Z H : X.IdealSheafData)
    (q : (Blowup.strictTransform π Z H).subscheme ⟶ H.subscheme)
    (hq : q ≫ H.subschemeι = (Blowup.strictTransform π Z H).subschemeι ≫ π)
    (D : X.IdealSheafData) (x : (Blowup.strictTransform π Z H).subscheme)
    (hx : π.base ((Blowup.strictTransform π Z H).subschemeι.base x) ∉ Z.support) :
    ∃ W : (Blowup.strictTransform π Z H).subscheme.Opens, x ∈ W ∧
      restrictIdeal ((Blowup.strictTransform π Z D).comap (Blowup.strictTransform π Z H).subschemeι) W =
        restrictIdeal (Blowup.strictTransform q (Z.comap H.subschemeι) (D.comap H.subschemeι)) W := by
  have : IsLocallyNoetherian (Blowup.strictTransform π Z H).subscheme :=
    isLocallyNoetherian_subscheme _
  have := quasiCompact_strictTransformι_of_isLocallyNoetherian π Z D
  have := quasiCompact_strictTransformι_of_isLocallyNoetherian q
    (Z.comap H.subschemeι) (D.comap H.subschemeι)
  have hZcomap : (Z.comap H.subschemeι).comap q
      = (Z.comap π).comap (Blowup.strictTransform π Z H).subschemeι := by
    rw [← AlgebraicGeometry.Scheme.IdealSheafData.comap_comp,
      ← AlgebraicGeometry.Scheme.IdealSheafData.comap_comp, hq]
  have hVmem : ∀ z : X₁, z ∈ (π ⁻¹ᵁ Z.support.compl) → π.base z ∉ Z.support := fun z hz => hz
  have hWmem : ∀ z : (Blowup.strictTransform π Z H).subscheme,
      z ∈ ((Blowup.strictTransform π Z H).subschemeι ⁻¹ᵁ (π ⁻¹ᵁ Z.support.compl)) →
        q.base z ∉ (Z.comap H.subschemeι).support := by
    intro z hz hmem
    have h1 : z ∈ ((Z.comap H.subschemeι).comap q).support := by
      rw [AlgebraicGeometry.Scheme.IdealSheafData.support_comap]
      exact hmem
    rw [hZcomap, AlgebraicGeometry.Scheme.IdealSheafData.support_comap] at h1
    have h2 : (Blowup.strictTransform π Z H).subschemeι.base z ∈ (Z.comap π).support := h1
    rw [AlgebraicGeometry.Scheme.IdealSheafData.support_comap] at h2
    have h3 : π.base ((Blowup.strictTransform π Z H).subschemeι.base z) ∈ Z.support := h2
    have hz' : π.base ((Blowup.strictTransform π Z H).subschemeι.base z) ∉ Z.support := hz
    exact hz' h3
  refine ⟨(Blowup.strictTransform π Z H).subschemeι ⁻¹ᵁ (π ⁻¹ᵁ Z.support.compl), hx, ?_⟩
  rw [restrictIdeal_comap_eq_comap_resLE_restrictIdeal (Blowup.strictTransform π Z H).subschemeι
      (Blowup.strictTransform π Z D) (π ⁻¹ᵁ Z.support.compl)
      ((Blowup.strictTransform π Z H).subschemeι ⁻¹ᵁ (π ⁻¹ᵁ Z.support.compl)) le_rfl,
    restrictIdeal_strictTransform_eq_comap_of_notMem_support π Z D _ hVmem,
    ← restrictIdeal_comap_eq_comap_resLE_restrictIdeal (Blowup.strictTransform π Z H).subschemeι
      (D.comap π) (π ⁻¹ᵁ Z.support.compl)
      ((Blowup.strictTransform π Z H).subschemeι ⁻¹ᵁ (π ⁻¹ᵁ Z.support.compl)) le_rfl,
    restrictIdeal_strictTransform_eq_comap_of_notMem_support q (Z.comap H.subschemeι)
      (D.comap H.subschemeι) _ hWmem,
    ← AlgebraicGeometry.Scheme.IdealSheafData.comap_comp,
    ← AlgebraicGeometry.Scheme.IdealSheafData.comap_comp, hq]
private theorem restrictIdeal_comap_strictTransform_eq_of_blowupChart {X X₁ : Scheme.{u}} {k : Type u} [Field k]
    {p : X ⟶ Spec (CommRingCat.of k)} {π : X₁ ⟶ X} [IsLocallyNoetherian X₁]
    {U : X.Opens} {m : ℕ} {c : EtaleChart p U m} {S : Finset (Fin m)} {s : Fin m}
    (B : BlowupChart π c S s) (hU : IsAffineOpen U) (hB : IsAffineOpen B.domain)
    (Z H : X.IdealSheafData) (hs : s ∈ S) (hZ : restrictIdeal Z U = c.coordIdeal S)
    (a : Fin m) (ha : a ∈ S) (has : a ≠ s) (hH : restrictIdeal H U = c.coordIdeal {a})
    (D : X.IdealSheafData)
    (hDd : restrictIdeal D U = ⊤ ∨ ∃ b : Fin m, b ≠ a ∧ restrictIdeal D U = c.coordIdeal {b})
    (q : (Blowup.strictTransform π Z H).subscheme ⟶ H.subscheme)
    (hq : q ≫ H.subschemeι = (Blowup.strictTransform π Z H).subschemeι ≫ π) :
    restrictIdeal ((Blowup.strictTransform π Z D).comap (Blowup.strictTransform π Z H).subschemeι)
        ((Blowup.strictTransform π Z H).subschemeι ⁻¹ᵁ B.domain) =
      restrictIdeal (Blowup.strictTransform q (Z.comap H.subschemeι) (D.comap H.subschemeι))
        ((Blowup.strictTransform π Z H).subschemeι ⁻¹ᵁ B.domain) := by
  have : IsLocallyNoetherian (Blowup.strictTransform π Z H).subscheme :=
    isLocallyNoetherian_subscheme _
  have := quasiCompact_strictTransformι_of_isLocallyNoetherian π Z D
  have := quasiCompact_strictTransformι_of_isLocallyNoetherian π Z H
  have := quasiCompact_strictTransformι_of_isLocallyNoetherian q
    (Z.comap H.subschemeι) (D.comap H.subschemeι)
  have hsa : s ∉ ({a} : Finset (Fin m)) := by
    simp only [Finset.mem_singleton]
    exact fun h => has h.symm
  obtain ⟨s', hs'⟩ := exists_complOrderEmb_eq m ({a} : Finset (Fin m)) hsa
  have hs'S : s' ∈ complEmbPreimage m S a := mem_complEmbPreimage_of_complOrderEmb_eq m S a hs hs'
  have hZ' : restrictIdeal (Z.comap H.subschemeι) (H.subschemeι ⁻¹ᵁ U)
      = (c.restrictToSubscheme hU H {a} hH).coordIdeal (complEmbPreimage m S a) :=
    restrictIdeal_comap_subschemeι_eq_coordIdeal c hU Z H S a hZ hH
  have hFa : restrictIdeal (Blowup.strictTransform π Z H) B.domain = B.chart.coordIdeal {a} :=
    B.restrictIdeal_strictTransform_of_mem_of_ne Z H hs hZ a ha has hH
  have hBmap : (B.restrictToStrictTransform hU hB Z H hs hZ a ha has hH s' hs' q hq).chart.map
      = (B.chart.restrictToSubscheme hB (Blowup.strictTransform π Z H) {a} hFa).map :=
    B.restrictToStrictTransform_chart_map hU hB Z H hs hZ a ha has hH s' hs' q hq
  rcases hDd with hDtop | ⟨b, hba, hDb⟩
  · have hL : restrictIdeal ((Blowup.strictTransform π Z D).comap (Blowup.strictTransform π Z H).subschemeι)
        ((Blowup.strictTransform π Z H).subschemeι ⁻¹ᵁ B.domain) = ⊤ :=
      restrictIdeal_comap_subschemeι_eq_top (Blowup.strictTransform π Z H) B.domain
        (Blowup.strictTransform π Z D) (B.restrictIdeal_strictTransform_of_eq_top Z D hDtop)
    have hR : restrictIdeal (Blowup.strictTransform q (Z.comap H.subschemeι) (D.comap H.subschemeι))
        ((Blowup.strictTransform π Z H).subschemeι ⁻¹ᵁ B.domain) = ⊤ := by
      have h := (B.restrictToStrictTransform hU hB Z H hs hZ a ha has hH s'
          hs' q hq).restrictIdeal_strictTransform_of_eq_top (Z.comap H.subschemeι)
          (D.comap H.subschemeι) (restrictIdeal_comap_subschemeι_eq_top H U D hDtop)
      exact h
    rw [hL, hR]
  · have hb : b ∉ ({a} : Finset (Fin m)) := by
      simp only [Finset.mem_singleton]
      exact hba
    obtain ⟨b', hb'⟩ := exists_complOrderEmb_eq m ({a} : Finset (Fin m)) hb
    have hDb' : restrictIdeal D U = c.coordIdeal {complOrderEmb m {a} b'} := by
      rw [hb']
      exact hDb
    have hRD : restrictIdeal (D.comap H.subschemeι) (H.subschemeι ⁻¹ᵁ U)
        = (c.restrictToSubscheme hU H {a} hH).coordIdeal {b'} :=
      EtaleChart.restrictToSubscheme_coordIdeal_singleton c hU H {a} hH b' D hDb'
    have hiff : (b = s) ↔ (b' = s') := by
      constructor
      · intro h
        apply (complOrderEmb m ({a} : Finset (Fin m))).injective
        rw [hb', hs', h]
      · intro h
        rw [← hb', ← hs', h]
    by_cases hbs : b = s
    · have hL : restrictIdeal ((Blowup.strictTransform π Z D).comap (Blowup.strictTransform π Z H).subschemeι)
          ((Blowup.strictTransform π Z H).subschemeι ⁻¹ᵁ B.domain) = ⊤ := by
        refine restrictIdeal_comap_subschemeι_eq_top (Blowup.strictTransform π Z H) B.domain
          (Blowup.strictTransform π Z D) ?_
        rw [B.restrictIdeal_strictTransform_coordIdeal Z D hs hZ b hDb, if_pos hbs]
      have hR : restrictIdeal (Blowup.strictTransform q (Z.comap H.subschemeι) (D.comap H.subschemeι))
          ((Blowup.strictTransform π Z H).subschemeι ⁻¹ᵁ B.domain) = ⊤ := by
        have h := (B.restrictToStrictTransform hU hB Z H hs hZ a ha has hH s'
            hs' q hq).restrictIdeal_strictTransform_coordIdeal (Z.comap H.subschemeι)
            (D.comap H.subschemeι) hs'S hZ' b' hRD
        rw [if_pos (hiff.mp hbs)] at h
        exact h
      rw [hL, hR]
    · have hL : restrictIdeal ((Blowup.strictTransform π Z D).comap (Blowup.strictTransform π Z H).subschemeι)
          ((Blowup.strictTransform π Z H).subschemeι ⁻¹ᵁ B.domain)
          = (B.chart.restrictToSubscheme hB (Blowup.strictTransform π Z H) {a} hFa).coordIdeal {b'} := by
        refine EtaleChart.restrictToSubscheme_coordIdeal_singleton B.chart hB
          (Blowup.strictTransform π Z H) {a} hFa b' (Blowup.strictTransform π Z D) ?_
        rw [B.restrictIdeal_strictTransform_coordIdeal Z D hs hZ b hDb, if_neg hbs, hb']
      have hR : restrictIdeal (Blowup.strictTransform q (Z.comap H.subschemeι) (D.comap H.subschemeι))
          ((Blowup.strictTransform π Z H).subschemeι ⁻¹ᵁ B.domain)
          = (B.restrictToStrictTransform hU hB Z H hs hZ a ha has hH s'
              hs' q hq).chart.coordIdeal {b'} := by
        have h := (B.restrictToStrictTransform hU hB Z H hs hZ a ha has hH s'
            hs' q hq).restrictIdeal_strictTransform_coordIdeal (Z.comap H.subschemeι)
            (D.comap H.subschemeι) hs'S hZ' b' hRD
        rw [if_neg (fun hxx => hbs (hiff.mpr hxx))] at h
        exact h
      rw [hL, hR]
      exact coordIdeal_eq_of_map_eq
        (B.chart.restrictToSubscheme hB (Blowup.strictTransform π Z H) {a} hFa)
        (B.restrictToStrictTransform hU hB Z H hs hZ a ha has hH s' hs' q hq).chart
        hBmap.symm {b'}
private theorem exists_restrictIdeal_eq_of_mem_preimage {X X₁ : Scheme.{u}} {k : Type u} [Field k]
    {p : X ⟶ Spec (CommRingCat.of k)} (π : X₁ ⟶ X) [IsLocallyNoetherian X₁]
    (Z H : X.IdealSheafData) (hπ : Blowup.IsBlowupAlongIdealSheaf π Z)
    (q : (Blowup.strictTransform π Z H).subscheme ⟶ H.subscheme)
    (hq : q ≫ H.subschemeι = (Blowup.strictTransform π Z H).subschemeι ≫ π)
    (D : X.IdealSheafData) {U : X.Opens} (hU : IsAffineOpen U) {m : ℕ} (c : EtaleChart p U m)
    {S : Finset (Fin m)} (hZ : restrictIdeal Z U = c.coordIdeal S) {a : Fin m} (ha : a ∈ S)
    (hH : restrictIdeal H U = c.coordIdeal {a})
    (hDd : restrictIdeal D U = ⊤ ∨ ∃ b : Fin m, b ≠ a ∧ restrictIdeal D U = c.coordIdeal {b})
    (x : (Blowup.strictTransform π Z H).subscheme)
    (hxU : (Blowup.strictTransform π Z H).subschemeι.base x ∈ π ⁻¹ᵁ U) :
    ∃ W : (Blowup.strictTransform π Z H).subscheme.Opens, x ∈ W ∧
      restrictIdeal ((Blowup.strictTransform π Z D).comap (Blowup.strictTransform π Z H).subschemeι) W =
        restrictIdeal (Blowup.strictTransform q (Z.comap H.subschemeι) (D.comap H.subschemeι)) W := by
  have : IsLocallyNoetherian (Blowup.strictTransform π Z H).subscheme :=
    isLocallyNoetherian_subscheme _
  have := quasiCompact_strictTransformι_of_isLocallyNoetherian π Z H
  obtain ⟨s, hs, hmem⟩ := exists_mem_domain_blowupChart_of_isBlowupAlongIdealSheaf π c S hπ hZ
    ((Blowup.strictTransform π Z H).subschemeι.base x) hxU
  have has : a ≠ s := by
    intro hasEq
    have hH' : restrictIdeal H U = c.coordIdeal {s} := by rw [hH, hasEq]
    have hbot := (blowupChartOfIsBlowup π c S hπ hZ s hs).strictTransform_subschemeι_preimage_domain_eq_bot
      Z H hs hZ hH'
    have hx0 : x ∈ (Blowup.strictTransform π Z H).subschemeι ⁻¹ᵁ
        (blowupChartOfIsBlowup π c S hπ hZ s hs).domain := hmem
    rw [hbot] at hx0
    exact hx0
  obtain ⟨V, hVle, hVaff, hxV⟩ :=
    (blowupChartOfIsBlowup π c S hπ hZ s hs).exists_isAffineOpen_mem_le_domain
      ((Blowup.strictTransform π Z H).subschemeι.base x) hmem
  refine ⟨(Blowup.strictTransform π Z H).subschemeι ⁻¹ᵁ V, hxV, ?_⟩
  exact restrictIdeal_comap_strictTransform_eq_of_blowupChart ((blowupChartOfIsBlowup π c S hπ hZ s hs).restrict V hVle)
    hU hVaff Z H hs hZ a ha has hH D hDd q hq
end FunctorialResolution.EmbeddedResolution
end
end

set_option autoImplicit false
universe u
open CategoryTheory AlgebraicGeometry TopologicalSpace
noncomputable section
open FunctorialResolution FunctorialResolution.EmbeddedResolution
namespace FunctorialResolution.EmbeddedResolution
theorem _root_.solution {X X₁ : Scheme.{u}} {k : Type u} [Field k]
    (p : X ⟶ Spec (CommRingCat.of k)) (π : X₁ ⟶ X) [IsLocallyNoetherian X₁]
    (Z H : X.IdealSheafData) (E : List X.IdealSheafData)
    (hsnc : HasStrictNormalCrossingsWith p Z (H :: E)) (hHZ : H ≤ Z) (hπ : Blowup.IsBlowupAlongIdealSheaf π Z)
    (q : (Blowup.strictTransform π Z H).subscheme ⟶ H.subscheme)
    (hq : q ≫ H.subschemeι = (Blowup.strictTransform π Z H).subschemeι ≫ π)
    (D : X.IdealSheafData) (hD : D ∈ E) :
    (Blowup.strictTransform π Z D).comap (Blowup.strictTransform π Z H).subschemeι =
      Blowup.strictTransform q (Z.comap H.subschemeι) (D.comap H.subschemeι) := by
  refine eq_of_locally_restrictIdeal_eq _ _ (fun x => ?_)
  by_cases hx : π.base ((Blowup.strictTransform π Z H).subschemeι.base x) ∈ Z.support
  · obtain ⟨U, hyU, hU, m, c, S, hZc, hcase⟩ :=
      exists_etaleChart_of_hasStrictNormalCrossingsWith p Z H E hsnc D hD
        (π.base ((Blowup.strictTransform π Z H).subschemeι.base x)) hx
    rcases hcase with hHtop | ⟨a, hH, hDd⟩
    · exact (false_of_mem_preimage_of_restrictIdeal_eq_top π Z H hπ c hZc hHtop x hyU).elim
    · exact exists_restrictIdeal_eq_of_mem_preimage π Z H hπ q hq D hU c hZc
        (mem_of_restrictIdeal_eq_coordIdeal_of_le hU c Z H S a hHZ hH hZc
          (π.base ((Blowup.strictTransform π Z H).subschemeι.base x)) hyU hx) hH hDd x hyU
  · exact exists_restrictIdeal_eq_of_notMem_support π Z H q hq D x hx
end FunctorialResolution.EmbeddedResolution
