-- Prove2me | solution 1 for FunctorialResolution.EmbeddedResolution.controlledTransform_not_subset_support
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T18:04:43.160876+00:00
-- url     : https://prove2.me/submissions/7cf3b7bf-9b2b-49e0-89eb-152861fca108

import Mathlib
import Definitions.hex_08.hex_c9.Def_Development_ResolutionOfSingularities_Foundations_Blowup_BlowupProperties
import Definitions.hex_4d.hex_55.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IteratedBlowups_ClopenRestriction
import Definitions.hex_95.hex_22.Def_Development_ResolutionOfSingularities_Foundations_Blowup_StrictTransform
import Definitions.hex_ec.hex_c3.Def_Development_ResolutionOfSingularities_EmbeddedResolution_StrictTransformCharts_BlowupChart
import Definitions.hex_13.hex_25.Def_Development_ResolutionOfSingularities_EmbeddedResolution_StrictTransformCharts_BlowupChartComputations
import Definitions.hex_3e.hex_22.Def_Development_ResolutionOfSingularities_EmbeddedResolution_StrictTransformCharts_CoordinateBlowupChart
import Definitions.hex_33.hex_26.Def_Development_ResolutionOfSingularities_EmbeddedResolution_StrictTransformCharts_ExceptionalDivisorChart
import Definitions.hex_d2.hex_26.Def_Development_ResolutionOfSingularities_EmbeddedResolution_EtaleCoordinates_CoordinateDivisorSmoothness
import Definitions.hex_59.hex_01.Def_Development_ResolutionOfSingularities_EmbeddedResolution_EtaleCoordinates_StrictNormalCrossings
import Definitions.hex_3b.hex_f8.Def_Development_ResolutionOfSingularities_EmbeddedResolution_EtaleCoordinates_SmoothCenterChart
import Definitions.hex_be.hex_49.Def_Development_ResolutionOfSingularities_EmbeddedResolution_DerivativeIdeal_PowerContainmentAndOrderLocus
import Definitions.hex_49.hex_ba.Def_Development_ResolutionOfSingularities_EmbeddedResolution_DerivativeIdeal_IdealSheafOrder
import Definitions.hex_05.hex_63.Def_Development_ResolutionOfSingularities_Foundations_Schemes_IdealSheafData
import Definitions.hex_d0.hex_78.Def_Development_ResolutionOfSingularities_Foundations_BlowupUniversalProperty
import Definitions.hex_88.hex_bf.Def_Development_ResolutionOfSingularities_EmbeddedResolution_ResolutionOfSingularities
import Definitions.hex_8f.hex_26.Def_Development_ResolutionOfSingularities_EmbeddedResolution_StrictTransformCharts_ExceptionalMonomialOrder
import Theorems.hex_49.hex_1f.Thm_FunctorialResolution_EmbeddedResolution_exists_closure_singleton_eq_of_maximal_irreducible
import Theorems.hex_23.hex_24.Thm_FunctorialResolution_EmbeddedResolution_eq_of_mem_closure_singleton_of_maximal_irreducible
import Theorems.hex_14.hex_b2.Thm_FunctorialResolution_EmbeddedResolution_ideal_le_comap_pow_succ_of_map_le_span_pow_mul
import Theorems.hex_ab.hex_4e.Thm_AlgebraicGeometry_Scheme_IdealSheafData_comap_ideal_eq_map_appLE
import Theorems.hex_36.hex_58.Thm_AlgebraicGeometry_Scheme_IdealSheafData_mem_support_iff_ideal_le_primeIdealOf
import Theorems.hex_f8.hex_92.Thm_FunctorialResolution_Blowup_exceptionalIdeal_eq_comap
import Theorems.hex_22.hex_14.Thm_FunctorialResolution_EmbeddedResolution_coord_mem_nonZeroDivisors
import Theorems.hex_c4.hex_21.Thm_FunctorialResolution_EmbeddedResolution_exceptionalIdeal_ideal_blowupChart_domain
import Theorems.hex_5c.hex_33.Thm_FunctorialResolution_EmbeddedResolution_exceptionalQuotientEquiv_mk_appLE
import Theorems.hex_b5.hex_10.Thm_FunctorialResolution_EmbeddedResolution_exceptionalQuotientEquiv_mk_coord
import Theorems.hex_93.hex_16.Thm_FunctorialResolution_EmbeddedResolution_exists_chart_ideal_eq_span_coord
import Theorems.hex_9d.hex_fc.Thm_FunctorialResolution_EmbeddedResolution_exists_mem_domain_blowupChart_of_isBlowupAlongIdealSheaf
import Theorems.hex_ae.hex_51.Thm_FunctorialResolution_EmbeddedResolution_ideal_le_pow_of_restrictIdeal_eq_coordIdeal
import Theorems.hex_e3.hex_a9.Thm_FunctorialResolution_EmbeddedResolution_ideal_le_primeIdealOf
import Theorems.hex_12.hex_60.Thm_FunctorialResolution_EmbeddedResolution_le_orderAt_iff
import Theorems.hex_d9.hex_19.Thm_FunctorialResolution_EmbeddedResolution_mem_orderAtLeastLocus_iff
import Theorems.hex_08.hex_82.Thm_FunctorialResolution_EmbeddedResolution_mem_support_iff_stalkIdeal_le_maximalIdeal
import Theorems.hex_5a.hex_18.Thm_FunctorialResolution_EmbeddedResolution_restrictIdeal_eq_coordIdeal_of_ideal_eq_span
import Theorems.hex_ea.hex_75.Thm_FunctorialResolution_EmbeddedResolution_stalkIdeal_eq_map_germ
import Theorems.hex_3b.hex_2b.Thm_P2M_FunctorialResolution_EmbeddedResolution_smooth_subscheme__comp_of_hasStrictNormalCrossingsWith_224aeeb9bb66

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
universe u
open CategoryTheory AlgebraicGeometry TopologicalSpace
noncomputable section
namespace FunctorialResolution.EmbeddedResolution
private theorem map_germ_primeIdealOf_le_maximalIdeal {X : Scheme.{u}} {U : X.Opens}
    (hU : IsAffineOpen U) (x : ↥U) :
    Ideal.map (CommRingCat.Hom.hom (X.presheaf.germ U x.1 x.2)) (hU.primeIdealOf x).asIdeal
      ≤ IsLocalRing.maximalIdeal ↑(X.presheaf.stalk x.1) := by
  have := hU.isLocalization_stalk x
  refine Ideal.map_le_iff_le_comap.mpr fun a ha => ?_
  rw [Ideal.mem_comap]
  exact (IsLocalization.AtPrime.to_map_mem_maximal_iff _ (hU.primeIdealOf x).asIdeal a).mpr ha
private theorem mem_support_iff_ideal_le_primeIdealOf {X : Scheme.{u}} (I : X.IdealSheafData)
    {U : X.Opens} (hU : IsAffineOpen U) (x : ↥U) :
    (x : X) ∈ I.support ↔ I.ideal ⟨U, hU⟩ ≤ (hU.primeIdealOf x).asIdeal := by
  constructor
  · intro hx
    exact ideal_le_primeIdealOf I hU x.2 hx
  · intro hx
    rw [mem_support_iff_stalkIdeal_le_maximalIdeal, stalkIdeal_eq_map_germ I (x : X) ⟨U, hU⟩ x.2]
    exact le_trans (Ideal.map_mono hx) (map_germ_primeIdealOf_le_maximalIdeal hU x)
private theorem le_orderAt_of_ideal_le_pow {X : Scheme.{u}} (J : X.IdealSheafData) {U : X.Opens}
    (hU : IsAffineOpen U) (x : ↥U) (n : ℕ)
    (h : J.ideal ⟨U, hU⟩ ≤ (hU.primeIdealOf x).asIdeal ^ n) :
    ((n : ℕ) : ℕ∞) ≤ orderAt J (x : X) := by
  rw [le_orderAt_iff, stalkIdeal_eq_map_germ J (x : X) ⟨U, hU⟩ x.2]
  calc Ideal.map (CommRingCat.Hom.hom (X.presheaf.germ U x.1 x.2)) (J.ideal ⟨U, hU⟩)
      ≤ Ideal.map (CommRingCat.Hom.hom (X.presheaf.germ U x.1 x.2))
          ((hU.primeIdealOf x).asIdeal ^ n) := Ideal.map_mono h
    _ = (Ideal.map (CommRingCat.Hom.hom (X.presheaf.germ U x.1 x.2))
          (hU.primeIdealOf x).asIdeal) ^ n := Ideal.map_pow _ _ _
    _ ≤ IsLocalRing.maximalIdeal ↑(X.presheaf.stalk x.1) ^ n :=
        Ideal.pow_right_mono (map_germ_primeIdealOf_le_maximalIdeal hU x) n
private theorem exists_primeIdealOf_eq {X : Scheme.{u}} {U : X.Opens}
    (hU : IsAffineOpen U) (q : PrimeSpectrum Γ(X, U)) :
    ∃ y : ↥U, hU.primeIdealOf y = q := by
  refine ⟨hU.isoSpec.inv.base q, ?_⟩
  have h0 := congrArg (fun f : Spec Γ(X, U) ⟶ Spec Γ(X, U) => f.base q) hU.isoSpec.inv_hom_id
  exact h0
end FunctorialResolution.EmbeddedResolution
end
end

set_option autoImplicit false
universe u
open CategoryTheory AlgebraicGeometry TopologicalSpace
noncomputable section
open FunctorialResolution FunctorialResolution.EmbeddedResolution
namespace FunctorialResolution.EmbeddedResolution
theorem _root_.solution {k : Type u} [Field k] [CharZero k]
    {X X₁ : Scheme.{u}} (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p]
    [IsLocallyNoetherian X] [IsLocallyNoetherian X₁]
    (Z : X.IdealSheafData) (E : List X.IdealSheafData) (hE : HasStrictNormalCrossingsWith p Z E)
    (π : X₁ ⟶ X) (hπ : Blowup.IsBlowupAlongIdealSheaf π Z)
    (J : X.IdealSheafData) (c : ℕ)
    (hord : ∀ x : X, x ∈ Z.support → orderAt J x = (c : ℕ∞))
    (J' : X₁.IdealSheafData)
    (htr : Blowup.exceptionalIdeal π Z ^ c * J' = J.comap π)
    (C : Set X₁)
    (hCirr : IsIrreducible C)
    (hCsub : C ⊆ ((Blowup.exceptionalIdeal π Z).support : Set X₁))
    (hCmax : ∀ T : Set X₁, IsIrreducible T →
      T ⊆ ((Blowup.exceptionalIdeal π Z).support : Set X₁) → C ⊆ T → T = C) :
    ¬ (C ⊆ (J'.support : Set X₁)) := by
  classical
  intro hCJ'
  have hZsm : AlgebraicGeometry.Smooth (Z.subschemeι ≫ p) :=
    smooth_subschemeι_comp_of_hasStrictNormalCrossingsWith Z E hE
  have hclosed : IsClosed ((Blowup.exceptionalIdeal π Z).support : Set X₁) :=
    (Blowup.exceptionalIdeal π Z).support.2
  obtain ⟨ξ, hξ⟩ := exists_closure_singleton_eq_of_maximal_irreducible hCirr hCsub hCmax hclosed
  have hξC : ξ ∈ C := by
    rw [← hξ]
    exact subset_closure rfl
  have hξE : ξ ∈ (Blowup.exceptionalIdeal π Z).support := hCsub hξC
  have hξJ : ξ ∈ J'.support := hCJ' hξC
  have hzZ : π.base ξ ∈ Z.support := by
    have h1 : ξ ∈ (Z.comap π).support := by
      rw [← Blowup.exceptionalIdeal_eq_comap π Z]; exact hξE
    rw [AlgebraicGeometry.Scheme.IdealSheafData.support_comap] at h1
    exact h1
  obtain ⟨U, hU, m, cc, S, hzU, hspan⟩ :=
    exists_chart_ideal_eq_span_coord p Z (π.base ξ) hzZ
  have hZU : restrictIdeal Z U = cc.coordIdeal S :=
    restrictIdeal_eq_coordIdeal_of_ideal_eq_span hU cc Z S hspan
  have hξU : ξ ∈ (TopologicalSpace.Opens.map π.base).obj U := hzU
  obtain ⟨s, hs, hξV⟩ := exists_mem_domain_blowupChart_of_isBlowupAlongIdealSheaf π cc S hπ hZU ξ hξU
  set B := blowupChartOfIsBlowup π cc S hπ hZU s hs with hBdef
  have hV : IsAffineOpen B.domain := isAffineOpen_blowupChart_domain hU hπ hZU hs
  set φ := (π.appLE U B.domain B.domain_le).hom with hφdef
  set P : Ideal Γ(X₁, B.domain) := (hV.primeIdealOf ⟨ξ, hξV⟩).asIdeal with hPdef
  have hPprime : P.IsPrime := (hV.primeIdealOf ⟨ξ, hξV⟩).isPrime
  have hexcid : (Blowup.exceptionalIdeal π Z).ideal ⟨B.domain, hV⟩
      = Ideal.span {B.chart.coord s} :=
    exceptionalIdeal_ideal_blowupChart_domain hU hπ hZU hs
  have hyP : B.chart.coord s ∈ P := by
    have h := (mem_support_iff_ideal_le_primeIdealOf (Blowup.exceptionalIdeal π Z) hV ⟨ξ, hξV⟩).mp hξE
    rw [hexcid] at h
    exact h (Ideal.mem_span_singleton_self _)
  have hJ'P : J'.ideal ⟨B.domain, hV⟩ ≤ P :=
    (mem_support_iff_ideal_le_primeIdealOf J' hV ⟨ξ, hξV⟩).mp hξJ
  have hφs : φ (cc.coord s) = B.chart.coord s := B.appLE_coord_self
  have hφ : ∀ i ∈ S, i ≠ s → φ (cc.coord i) = B.chart.coord i * B.chart.coord s := by
    intro i hi his
    exact B.appLE_coord_of_mem i hi his
  have hy : B.chart.coord s ∈ nonZeroDivisors Γ(X₁, B.domain) :=
    coord_mem_nonZeroDivisors hV B.chart s
  set e0 := exceptionalQuotientEquivOfIsBlowup hU hπ hZU hs with he0
  set e : (Γ(X₁, B.domain) ⧸ Ideal.span {B.chart.coord s}) ≃+*
      MvPolynomial ↥(S.erase s)
        (Γ(X, U) ⧸ Ideal.span (cc.coord '' (S : Set (Fin m)))) :=
    e0.trans (MvPolynomial.mapEquiv (↥(S.erase s)) (Ideal.quotEquivOfEq hspan)) with hedef
  have heC : ∀ a : Γ(X, U), e (Ideal.Quotient.mk (Ideal.span {B.chart.coord s}) (φ a)) =
      MvPolynomial.C (Ideal.Quotient.mk (Ideal.span (cc.coord '' (S : Set (Fin m)))) a) := by
    intro a
    have h1 : e0 (Ideal.Quotient.mk (Ideal.span {B.chart.coord s}) (φ a))
        = MvPolynomial.C ((Ideal.Quotient.mk (Z.ideal ⟨U, hU⟩)) a) :=
      exceptionalQuotientEquiv_mk_appLE hU hπ hZU hs a
    show MvPolynomial.map (Ideal.quotEquivOfEq hspan).toRingHom
        (e0 (Ideal.Quotient.mk (Ideal.span {B.chart.coord s}) (φ a)))
      = MvPolynomial.C (Ideal.Quotient.mk (Ideal.span (cc.coord '' (S : Set (Fin m)))) a)
    rw [h1, MvPolynomial.map_C]
    exact congrArg MvPolynomial.C (Ideal.quotEquivOfEq_mk hspan a)
  have heX : ∀ t : ↥(S.erase s),
      e (Ideal.Quotient.mk (Ideal.span {B.chart.coord s}) (B.chart.coord t.1))
        = MvPolynomial.X t := by
    intro t
    obtain ⟨hts, htS⟩ := Finset.mem_erase.mp t.2
    have h1 : e0 (Ideal.Quotient.mk (Ideal.span {B.chart.coord s}) (B.chart.coord t.1))
        = MvPolynomial.X ⟨t.1, Finset.mem_erase.mpr ⟨hts, htS⟩⟩ :=
      exceptionalQuotientEquiv_mk_coord hU hπ hZU hs t.1 htS hts
    show MvPolynomial.map (Ideal.quotEquivOfEq hspan).toRingHom
        (e0 (Ideal.Quotient.mk (Ideal.span {B.chart.coord s}) (B.chart.coord t.1)))
      = MvPolynomial.X t
    rw [h1]
    exact MvPolynomial.map_X _ _
  have hPmin : ∀ Q : Ideal Γ(X₁, B.domain), Q.IsPrime → Q ≤ P → B.chart.coord s ∈ Q → P ≤ Q := by
    intro Q hQ hQP hyQ
    have := hQ
    obtain ⟨pt, hpt⟩ := exists_primeIdealOf_eq hV ⟨Q, hQ⟩
    have hptE : (pt : X₁) ∈ (Blowup.exceptionalIdeal π Z).support := by
      rw [mem_support_iff_ideal_le_primeIdealOf (Blowup.exceptionalIdeal π Z) hV pt, hpt, hexcid]
      exact Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hyQ)
    have hcont : Continuous (hV.fromSpec.base) := hV.fromSpec.base.hom.continuous
    have hQP' : (⟨Q, hQ⟩ : PrimeSpectrum Γ(X₁, B.domain)) ≤ hV.primeIdealOf ⟨ξ, hξV⟩ := hQP
    have hmem : hV.primeIdealOf ⟨ξ, hξV⟩ ∈
        closure ({(⟨Q, hQ⟩ : PrimeSpectrum Γ(X₁, B.domain))} :
          Set (PrimeSpectrum Γ(X₁, B.domain))) :=
      (PrimeSpectrum.le_iff_mem_closure _ _).mp hQP'
    have hfξ : hV.fromSpec.base (hV.primeIdealOf ⟨ξ, hξV⟩) = ξ :=
      hV.fromSpec_primeIdealOf ⟨ξ, hξV⟩
    have hfQ : hV.fromSpec.base (⟨Q, hQ⟩ : PrimeSpectrum Γ(X₁, B.domain)) = (pt : X₁) := by
      rw [← hpt]
      exact hV.fromSpec_primeIdealOf pt
    have hpre : IsClosed (hV.fromSpec.base ⁻¹' (closure ({(pt : X₁)} : Set X₁))) :=
      IsClosed.preimage hcont isClosed_closure
    have hQin : (⟨Q, hQ⟩ : PrimeSpectrum Γ(X₁, B.domain)) ∈
        hV.fromSpec.base ⁻¹' (closure ({(pt : X₁)} : Set X₁)) := by
      show hV.fromSpec.base (⟨Q, hQ⟩ : PrimeSpectrum Γ(X₁, B.domain))
        ∈ closure ({(pt : X₁)} : Set X₁)
      rw [hfQ]
      exact subset_closure rfl
    have hmem2 := closure_minimal (Set.singleton_subset_iff.mpr hQin) hpre hmem
    have h2 : ξ ∈ closure ({(pt : X₁)} : Set X₁) := by
      have h3 : hV.fromSpec.base (hV.primeIdealOf ⟨ξ, hξV⟩)
          ∈ closure ({(pt : X₁)} : Set X₁) := hmem2
      rwa [hfξ] at h3
    have hxx := eq_of_mem_closure_singleton_of_maximal_irreducible hCirr hCsub hCmax hclosed
      hξ hptE h2
    have hpteq : pt = (⟨ξ, hξV⟩ : ↥(B.domain)) := Subtype.ext hxx
    rw [hpteq] at hpt
    exact le_of_eq (congrArg PrimeSpectrum.asIdeal hpt)
  have hcosupp : ∀ x : X, x ∈ Z.support → x ∈ U → x ∈ orderAtLeastLocus J c := by
    intro x hx _
    rw [mem_orderAtLeastLocus_iff]
    exact le_of_eq (hord x hx).symm
  have hJpow : J.ideal ⟨U, hU⟩ ≤ Ideal.span (cc.coord '' (S : Set (Fin m))) ^ c := by
    have h := ideal_le_pow_of_restrictIdeal_eq_coordIdeal p hU cc Z S hZU c J hcosupp
    rw [hspan] at h
    exact h
  have hmap : Ideal.map φ (J.ideal ⟨U, hU⟩)
      ≤ Ideal.span {B.chart.coord s ^ c} * J'.ideal ⟨B.domain, hV⟩ := by
    have h1 : (J.comap π).ideal ⟨B.domain, hV⟩ = Ideal.map φ (J.ideal ⟨U, hU⟩) :=
      AlgebraicGeometry.Scheme.IdealSheafData.comap_ideal_eq_map_appLE J π ⟨U, hU⟩
        ⟨B.domain, hV⟩ B.domain_le
    have h2 : ((Blowup.exceptionalIdeal π Z) ^ c * J').ideal ⟨B.domain, hV⟩
        = ((Blowup.exceptionalIdeal π Z).ideal ⟨B.domain, hV⟩) ^ c * J'.ideal ⟨B.domain, hV⟩ := by
      rw [show ((Blowup.exceptionalIdeal π Z) ^ c * J').ideal ⟨B.domain, hV⟩
          = ((Blowup.exceptionalIdeal π Z) ^ c).ideal ⟨B.domain, hV⟩ * J'.ideal ⟨B.domain, hV⟩ from rfl,
        AlgebraicGeometry.Scheme.IdealSheafData.ideal_pow]
      rfl
    rw [← h1, ← htr, h2, hexcid, ← Ideal.span_singleton_pow]
  have hle := ideal_le_comap_pow_succ_of_map_le_span_pow_mul φ cc.coord B.chart.coord S s hs hφs hφ hy
    e heC heX P hyP hPmin c (J.ideal ⟨U, hU⟩) hJpow (J'.ideal ⟨B.domain, hV⟩) hJ'P hmap
  have hQcprime : (Ideal.comap φ P).IsPrime := Ideal.comap_isPrime φ P
  obtain ⟨pt', hpt'q⟩ :=
    exists_primeIdealOf_eq hU ⟨Ideal.comap φ P, hQcprime⟩
  have hz'Z : (pt' : X) ∈ Z.support := by
    rw [mem_support_iff_ideal_le_primeIdealOf Z hU pt', hpt'q, hspan]
    refine Ideal.span_le.mpr ?_
    rintro a ⟨i, hi, rfl⟩
    have hiS : i ∈ S := hi
    show cc.coord i ∈ Ideal.comap φ P
    rw [Ideal.mem_comap]
    by_cases his : i = s
    · subst his
      rw [hφs]
      exact hyP
    · rw [hφ i hiS his]
      exact Ideal.mul_mem_left _ _ hyP
  have horder : ((c + 1 : ℕ) : ℕ∞) ≤ orderAt J (pt' : X) := by
    refine le_orderAt_of_ideal_le_pow J hU pt' (c + 1) ?_
    rw [hpt'q]
    exact hle
  rw [hord _ hz'Z] at horder
  have hcc : c + 1 ≤ c := by exact_mod_cast horder
  omega
end FunctorialResolution.EmbeddedResolution
