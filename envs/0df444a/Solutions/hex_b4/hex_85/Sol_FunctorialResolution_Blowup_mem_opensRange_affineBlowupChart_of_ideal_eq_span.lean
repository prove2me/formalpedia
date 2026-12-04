-- Prove2me | solution 1 for FunctorialResolution.Blowup.mem_opensRange_affineBlowupChart_of_ideal_eq_span
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T09:31:57.529481+00:00
-- url     : https://prove2.me/submissions/9682dac1-37e8-4997-b9d3-375a8b3527df

import Mathlib
import Definitions.hex_8c.hex_17.Def_Development_ResolutionOfSingularities_Foundations_Blowup_AffineBlowup
import Definitions.hex_6e.hex_6a.Def_Development_ResolutionOfSingularities_Foundations_Blowup_AffineBlowupCartier
import Definitions.hex_ca.hex_b3.Def_Development_ResolutionOfSingularities_Foundations_Blowup_ReesGrading
import Definitions.hex_05.hex_63.Def_Development_ResolutionOfSingularities_Foundations_Schemes_IdealSheafData
import Definitions.hex_d0.hex_78.Def_Development_ResolutionOfSingularities_Foundations_BlowupUniversalProperty
import Definitions.hex_04.hex_9c.Def_Development_ResolutionOfSingularities_Foundations_Blowup_AffineBlowupChartPreimages
import Theorems.hex_8e.hex_f6.Thm_FunctorialResolution_Blowup_sectionsRingHom_restrict
import Theorems.hex_6f.hex_f0.Thm_FunctorialResolution_Blowup_comap_specIdealSheaf_ideal
import Theorems.hex_06.hex_2f.Thm_FunctorialResolution_Blowup_chartSectionsRingHom_apply
import Theorems.hex_40.hex_83.Thm_FunctorialResolution_Blowup_chartSectionsRingHom_chartRingHom
import Theorems.hex_88.hex_eb.Thm_FunctorialResolution_Blowup_comap_specIdealSheaf_ideal_eq_span
import Theorems.hex_bf.hex_14.Thm_FunctorialResolution_Blowup_chartFraction_eq_mk
import Theorems.hex_fa.hex_86.Thm_FunctorialResolution_Blowup_chartRingHom_coe_eq_chartFraction_mul
import Theorems.hex_ae.hex_ea.Thm_FunctorialResolution_Blowup_chartSectionsIso_hom_apply
import Theorems.hex_e4.hex_c9.Thm_FunctorialResolution_Blowup_reesDegreeZeroEquiv_apply
import Theorems.hex_bb.hex_20.Thm_FunctorialResolution_Blowup_reesGenerator_mem_reesGrading
import Theorems.hex_b2.hex_59.Thm_P2M_FunctorialResolution_Blowup_affineBlowupChart_eq_away__6f5d034cade6
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] FunctorialResolution.Blowup.reesDegreeZeroEquiv_apply


section
open CategoryTheory AlgebraicGeometry Opposite
noncomputable section
namespace FunctorialResolution.Blowup
universe u
private theorem mem_nonZeroDivisors_of_span_singleton_eq {B : Type u} [CommRing B] {s t : B}
    (hs : s ∈ nonZeroDivisors B)
    (hst : Ideal.span ({s} : Set B) = Ideal.span ({t} : Set B)) :
    t ∈ nonZeroDivisors B := by
  obtain ⟨hs1, hs2⟩ := mem_nonZeroDivisors_iff.mp hs
  have h1 : t ∈ Ideal.span ({s} : Set B) := by
    rw [hst]; exact Ideal.mem_span_singleton_self t
  have h2 : s ∈ Ideal.span ({t} : Set B) := by
    rw [← hst]; exact Ideal.mem_span_singleton_self s
  obtain ⟨u, hu⟩ := Ideal.mem_span_singleton'.mp h1
  obtain ⟨v, hv⟩ := Ideal.mem_span_singleton'.mp h2
  have h3 : v * (u * s) = s := by rw [hu, hv]
  have hss : s * (1 - v * u) = 0 := by linear_combination -h3
  have h4 : (1 : B) - v * u = 0 := hs1 _ hss
  have hvu : v * u = 1 := by linear_combination -h4
  have key : ∀ y : B, t * y = 0 → y = 0 := by
    intro y hy
    have h5 : s * (u * y) = 0 := by linear_combination hy + y * hu
    have h6 : u * y = 0 := hs1 _ h5
    linear_combination v * h6 - y * hvu
  rw [mem_nonZeroDivisors_iff]
  exact ⟨key, fun y hy => key y (by rw [mul_comm]; exact hy)⟩
private theorem map_sectionsRingHom_restrict {R : Type u} [CommRing R] (I : Ideal R)
    {W : Scheme.{u}} (g : W ⟶ Spec (CommRingCat.of R)) {V V' : W.Opens} (hV : V' ≤ V) :
    Ideal.map (sectionsRingHom g V') I
      = Ideal.map (W.presheaf.map (homOfLE hV).op).hom (Ideal.map (sectionsRingHom g V) I) := by
  have e : (W.presheaf.map (homOfLE hV).op).hom.comp (sectionsRingHom g V) = sectionsRingHom g V' :=
    RingHom.ext fun x => (sectionsRingHom_restrict g hV x).symm
  rw [Ideal.map_map, e]
private theorem exists_mem_opensRange_affineBlowupChart {R : Type u} [CommRing R] (I : Ideal R)
    (p : ↥(affineBlowup I)) :
    ∃ c : ↥I, p ∈ (affineBlowupChart I c).opensRange := by
  have hcov : (⨆ c : ↥I, (affineBlowupChart I c).opensRange) = ⊤ := by
    simp only [opensRange_affineBlowupChart_eq_basicOpen]
    exact iSup_proj_basicOpen_reesGenerator_eq_top I
  have hp : p ∈ (⨆ c : ↥I, (affineBlowupChart I c).opensRange) := by
    rw [hcov]; trivial
  simpa using hp
private theorem restrict_basicOpen_mem_nonZeroDivisors {W : Scheme.{u}} {U : W.Opens}
    (hU : IsAffineOpen U) (r : ↥Γ(W, U)) {s : ↥Γ(W, U)} (hs : s ∈ nonZeroDivisors ↥Γ(W, U))
    (hle : W.basicOpen r ≤ U) :
    (W.presheaf.map (homOfLE hle).op).hom s ∈ nonZeroDivisors ↥Γ(W, W.basicOpen r) := by
  have := hU.isLocalization_basicOpen r
  exact IsLocalization.nonZeroDivisors_le_comap (Submonoid.powers r)
    ↥Γ(W, W.basicOpen r) hs
private theorem isLocalizationElem_eq_chartFraction {R : Type u} [CommRing R] (I : Ideal R)
    (c a : ↥I) :
    HomogeneousLocalization.Away.isLocalizationElem
        (reesGenerator_mem_reesGrading I c) (reesGenerator_mem_reesGrading I a)
      = chartFraction I c a := by
  apply HomogeneousLocalization.val_injective
  rw [chartFraction_eq_mk]
  simp [HomogeneousLocalization.Away.isLocalizationElem, HomogeneousLocalization.val_mk, pow_one]
private theorem affineBlowupChart_preimage_basicOpen {R : Type u} [CommRing R] (I : Ideal R)
    (c : ↥I) (z : HomogeneousLocalization.Away (reesGrading I) (reesGenerator I c)) :
    affineBlowupChart I c ⁻¹ᵁ
        ((affineBlowup I).basicOpen ((chartSectionsIso I c).hom.hom z))
      = PrimeSpectrum.basicOpen z := by
  have e : (⊤ : (Spec (CommRingCat.of
        (HomogeneousLocalization.Away (reesGrading I) (reesGenerator I c)))).Opens)
      ≤ affineBlowupChart I c ⁻¹ᵁ (affineBlowupChart I c ''ᵁ ⊤) := by
    intro x _
    exact ⟨x, trivial, rfl⟩
  have happ : (affineBlowupChart I c).appLE (affineBlowupChart I c ''ᵁ ⊤) ⊤ e
      = ((affineBlowupChart I c).appIso ⊤).hom := by
    rw [Scheme.Hom.appIso_hom]
    rfl
  have hiso : (((affineBlowupChart I c).appIso ⊤).hom).hom ((chartSectionsIso I c).hom.hom z)
      = (Scheme.ΓSpecIso (CommRingCat.of
          (HomogeneousLocalization.Away (reesGrading I) (reesGenerator I c)))).inv.hom z := by
    rw [chartSectionsIso_hom_apply]
    exact congrArg
      (fun φ : Γ(Spec (CommRingCat.of
            (HomogeneousLocalization.Away (reesGrading I) (reesGenerator I c))), ⊤) ⟶
          Γ(Spec (CommRingCat.of
            (HomogeneousLocalization.Away (reesGrading I) (reesGenerator I c))), ⊤) =>
        φ.hom ((Scheme.ΓSpecIso (CommRingCat.of
          (HomogeneousLocalization.Away (reesGrading I) (reesGenerator I c)))).inv.hom z))
      ((affineBlowupChart I c).appIso ⊤).inv_hom_id
  have h2 : (Spec (CommRingCat.of
        (HomogeneousLocalization.Away (reesGrading I) (reesGenerator I c)))).basicOpen
        ((Scheme.ΓSpecIso (CommRingCat.of
          (HomogeneousLocalization.Away (reesGrading I) (reesGenerator I c)))).inv.hom z)
      = PrimeSpectrum.basicOpen z :=
    basicOpen_eq_of_affine
      (R := CommRingCat.of (HomogeneousLocalization.Away (reesGrading I) (reesGenerator I c))) z
  have h1 : (Spec (CommRingCat.of
        (HomogeneousLocalization.Away (reesGrading I) (reesGenerator I c)))).basicOpen
        (((affineBlowupChart I c).appLE (affineBlowupChart I c ''ᵁ ⊤) ⊤ e).hom
          ((chartSectionsIso I c).hom.hom z))
      = ⊤ ⊓ affineBlowupChart I c ⁻¹ᵁ
          ((affineBlowup I).basicOpen ((chartSectionsIso I c).hom.hom z)) :=
    Scheme.basicOpen_appLE (affineBlowupChart I c) ⊤ (affineBlowupChart I c ''ᵁ ⊤) e
      ((chartSectionsIso I c).hom.hom z)
  rw [happ, hiso, h2, top_inf_eq] at h1
  exact h1.symm
private theorem basicOpen_chartFraction_le_opensRange {R : Type u} [CommRing R] (I : Ideal R)
    (c a : ↥I) :
    (affineBlowup I).basicOpen ((chartSectionsIso I c).hom.hom (chartFraction I c a))
      ≤ (affineBlowupChart I a).opensRange := by
  have hpre : affineBlowupChart I c ⁻¹ᵁ (affineBlowupChart I a).opensRange
      = PrimeSpectrum.basicOpen (chartFraction I c a) := by
    rw [opensRange_affineBlowupChart_eq_basicOpen, affineBlowupChart_eq_awayι, ← isLocalizationElem_eq_chartFraction I c a]
    exact Proj.awayι_preimage_basicOpen (reesGrading I) (reesGenerator_mem_reesGrading I c) Nat.one_pos
      (reesGenerator_mem_reesGrading I a) Nat.one_pos
  intro p hp
  have hsub : (affineBlowup I).basicOpen ((chartSectionsIso I c).hom.hom (chartFraction I c a))
      ≤ affineBlowupChart I c ''ᵁ ⊤ := Scheme.basicOpen_le _ _
  obtain ⟨q, -, hq⟩ := hsub hp
  rw [← hq] at hp
  have hq2 : q ∈ affineBlowupChart I c ⁻¹ᵁ
      ((affineBlowup I).basicOpen ((chartSectionsIso I c).hom.hom (chartFraction I c a))) := hp
  rw [affineBlowupChart_preimage_basicOpen, ← hpre] at hq2
  rw [← hq]
  exact hq2
private theorem basicOpen_chartSectionsRingHom {R : Type u} [CommRing R] (I : Ideal R) {W : Scheme.{u}}
    (h : W ⟶ affineBlowup I) (c : ↥I) (V : W.Opens)
    (hV : V ≤ h ⁻¹ᵁ (affineBlowupChart I c ''ᵁ ⊤))
    (z : HomogeneousLocalization.Away (reesGrading I) (reesGenerator I c)) :
    W.basicOpen (chartSectionsRingHom I h c V hV z)
      = V ⊓ h ⁻¹ᵁ ((affineBlowup I).basicOpen ((chartSectionsIso I c).hom.hom z)) := by
  rw [chartSectionsRingHom_apply]
  exact Scheme.basicOpen_appLE h V (affineBlowupChart I c ''ᵁ ⊤) hV
    ((chartSectionsIso I c).hom.hom z)
private theorem mem_opensRange_of_mem_basicOpen_chartSectionsRingHom {R : Type u} [CommRing R]
    (I : Ideal R) {W : Scheme.{u}} (h : W ⟶ affineBlowup I) (c a : ↥I) (V : W.Opens)
    (hV : V ≤ h ⁻¹ᵁ (affineBlowupChart I c ''ᵁ ⊤)) {w : ↥W}
    (hw : w ∈ W.basicOpen (chartSectionsRingHom I h c V hV (chartFraction I c a))) :
    h.base w ∈ (affineBlowupChart I a).opensRange := by
  rw [basicOpen_chartSectionsRingHom I h c V hV (chartFraction I c a)] at hw
  have hw2 : h.base w ∈
      (affineBlowup I).basicOpen ((chartSectionsIso I c).hom.hom (chartFraction I c a)) := hw.2
  exact basicOpen_chartFraction_le_opensRange I c a hw2
end FunctorialResolution.Blowup
end
end

set_option autoImplicit false
open CategoryTheory AlgebraicGeometry Opposite
noncomputable section
open FunctorialResolution FunctorialResolution.Blowup
universe u
namespace FunctorialResolution.Blowup
theorem _root_.solution {R : Type u} [CommRing R]
    (I : Ideal R) {W : Scheme.{u}} (h : W ⟶ affineBlowup I)
    (hcart : IsLocallyGeneratedByNonZeroDivisor ((specIdealSheaf I).comap (h ≫ AffineBlowup.toSpec I)))
    (w : ↥W) (a : ↥I)
    (hex : ∃ V : W.affineOpens, w ∈ (V : W.Opens) ∧
      ((specIdealSheaf I).comap (h ≫ AffineBlowup.toSpec I)).ideal V =
        Ideal.span
          {sectionsRingHom (h ≫ AffineBlowup.toSpec I) (V : W.Opens) (a : R)}) :
    h.base w ∈ (affineBlowupChart I a).opensRange := by
  obtain ⟨V, hwV, hVspan⟩ := hex
  obtain ⟨c, hc⟩ := exists_mem_opensRange_affineBlowupChart I (h.base w)
  obtain ⟨Uaff, g, hwU, hgnzd, hUspan⟩ := hcart w
  have hwpre : w ∈ ((V : W.Opens) ⊓ h ⁻¹ᵁ (affineBlowupChart I c ''ᵁ ⊤) : W.Opens) := by
    refine ⟨hwV, ?_⟩
    rw [Scheme.Hom.image_top_eq_opensRange]
    exact hc
  obtain ⟨r, hrle, hwr⟩ := Uaff.2.exists_basicOpen_le
    (⟨w, hwpre⟩ : ↥((V : W.Opens) ⊓ h ⁻¹ᵁ (affineBlowupChart I c ''ᵁ ⊤) : W.Opens)) hwU
  have hbaff : IsAffineOpen (W.basicOpen r) := Uaff.2.basicOpen r
  have hVV : W.basicOpen r ≤ (V : W.Opens) := le_trans hrle inf_le_left
  have hVc : W.basicOpen r ≤ h ⁻¹ᵁ (affineBlowupChart I c ''ᵁ ⊤) := le_trans hrle inf_le_right
  have hVU : W.basicOpen r ≤ (Uaff : W.Opens) := W.basicOpen_le r
  have hmapSpan : Ideal.map (sectionsRingHom (h ≫ AffineBlowup.toSpec I) (W.basicOpen r)) I
      = Ideal.span {sectionsRingHom (h ≫ AffineBlowup.toSpec I) (W.basicOpen r) (c : R)} := by
    have e1 := comap_specIdealSheaf_ideal I (h ≫ AffineBlowup.toSpec I)
      (⟨W.basicOpen r, hbaff⟩ : W.affineOpens)
    have e2 := comap_specIdealSheaf_ideal_eq_span I h c
      (⟨W.basicOpen r, hbaff⟩ : W.affineOpens) hVc
    exact e1.symm.trans e2
  have hmapPow : Ideal.map (sectionsRingHom (h ≫ AffineBlowup.toSpec I) (W.basicOpen r)) I
      = Ideal.span {sectionsRingHom (h ≫ AffineBlowup.toSpec I) (W.basicOpen r) (a : R)} := by
    have e1 : Ideal.map (sectionsRingHom (h ≫ AffineBlowup.toSpec I) (V : W.Opens)) I
        = Ideal.span {sectionsRingHom (h ≫ AffineBlowup.toSpec I) (V : W.Opens) (a : R)} :=
      (comap_specIdealSheaf_ideal I (h ≫ AffineBlowup.toSpec I) V).symm.trans hVspan
    rw [map_sectionsRingHom_restrict I (h ≫ AffineBlowup.toSpec I) hVV, e1, Ideal.map_span,
      Set.image_singleton, ← sectionsRingHom_restrict (h ≫ AffineBlowup.toSpec I) hVV (a : R)]
  have hmapEq : Ideal.map (sectionsRingHom (h ≫ AffineBlowup.toSpec I) (W.basicOpen r)) I
      = Ideal.span {(W.presheaf.map (homOfLE hVU).op).hom g} := by
    have e1 : Ideal.map (sectionsRingHom (h ≫ AffineBlowup.toSpec I) (Uaff : W.Opens)) I
        = Ideal.span {g} :=
      (comap_specIdealSheaf_ideal I (h ≫ AffineBlowup.toSpec I) Uaff).symm.trans hUspan
    rw [map_sectionsRingHom_restrict I (h ≫ AffineBlowup.toSpec I) hVU, e1, Ideal.map_span,
      Set.image_singleton]
  have hcnzd : sectionsRingHom (h ≫ AffineBlowup.toSpec I) (W.basicOpen r) (c : R)
      ∈ nonZeroDivisors ↥Γ(W, W.basicOpen r) :=
    mem_nonZeroDivisors_of_span_singleton_eq (restrict_basicOpen_mem_nonZeroDivisors Uaff.2 r hgnzd hVU)
      (hmapEq.symm.trans hmapSpan)
  have hkey : sectionsRingHom (h ≫ AffineBlowup.toSpec I) (W.basicOpen r) (a : R)
      = chartSectionsRingHom I h c (W.basicOpen r) hVc (chartFraction I c a) *
        sectionsRingHom (h ≫ AffineBlowup.toSpec I) (W.basicOpen r) (c : R) := by
    rw [← chartSectionsRingHom_chartRingHom I h c (W.basicOpen r) hVc (a : R),
      ← chartSectionsRingHom_chartRingHom I h c (W.basicOpen r) hVc (c : R), ← map_mul,
      chartRingHom_coe_eq_chartFraction_mul I c a]
  have hcmem : sectionsRingHom (h ≫ AffineBlowup.toSpec I) (W.basicOpen r) (c : R)
      ∈ Ideal.span {sectionsRingHom (h ≫ AffineBlowup.toSpec I) (W.basicOpen r) (a : R)} := by
    rw [← hmapPow]
    exact Ideal.mem_map_of_mem _ c.2
  obtain ⟨d, hd⟩ := Ideal.mem_span_singleton'.mp hcmem
  have hnz := mem_nonZeroDivisors_iff.mp hcnzd
  have h1 : sectionsRingHom (h ≫ AffineBlowup.toSpec I) (W.basicOpen r) (c : R) *
      (1 - d * chartSectionsRingHom I h c (W.basicOpen r) hVc (chartFraction I c a)) = 0 := by
    linear_combination -hd + d * hkey
  have h2 : (1 : ↥Γ(W, W.basicOpen r)) -
      d * chartSectionsRingHom I h c (W.basicOpen r) hVc (chartFraction I c a) = 0 := hnz.1 _ h1
  have hunit : IsUnit (chartSectionsRingHom I h c (W.basicOpen r) hVc (chartFraction I c a)) :=
    ⟨⟨chartSectionsRingHom I h c (W.basicOpen r) hVc (chartFraction I c a), d,
      by linear_combination -h2, by linear_combination -h2⟩, rfl⟩
  have hmem : w ∈ W.basicOpen (chartSectionsRingHom I h c (W.basicOpen r) hVc (chartFraction I c a)) := by
    rw [W.basicOpen_of_isUnit hunit]
    exact hwr
  exact mem_opensRange_of_mem_basicOpen_chartSectionsRingHom I h c a (W.basicOpen r) hVc hmem
end FunctorialResolution.Blowup
