-- Prove2me | solution 1 for PositivityTheory.HtPt.Mf.coordTie_of_all
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T12:53:11.250306+00:00
-- url     : https://prove2.me/submissions/52c8bbe8-cf0b-4b9d-b94e-8735bf50e925

import Mathlib
import Definitions.hex_87.hex_52.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_DvrData
import Definitions.hex_4b.hex_be.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_GlueApplyOfNotInFibre
import Definitions.hex_ea.hex_36.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_MemEigSpOfMemHtDual
import Definitions.hex_47.hex_d6.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsFullLevelAt
import Definitions.hex_e0.hex_b3.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IsClopenSpecializationsGenPt
import Definitions.hex_f6.hex_23.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GermGenPtInjectiveRangeRegAt
import Definitions.hex_e2.hex_28.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_EssFiniteTypeOfFiniteDimensional
import Definitions.hex_43.hex_76.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_MfBase
import Definitions.hex_5c.hex_e0.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_MfCoords
import Theorems.hex_32.hex_9b.Thm_PositivityTheory_HtPt_Mf_genMap_germ_eq
import Theorems.hex_7b.hex_b2.Thm_PositivityTheory_HtPt_Mf_inChart_iff
import Theorems.hex_07.hex_49.Thm_GlobalTheory_CompanionTheory_Ar_CoordInhab_inChart_iff
import Theorems.hex_88.hex_21.Thm_GlobalTheory_Points_valR_add
import Theorems.hex_c7.hex_d2.Thm_GlobalTheory_ProjSpace_aeval_ratio_surjective
import Theorems.hex_3e.hex_e7.Thm_GlobalTheory_ProjSpace_algebraMap_sections_eq
import Theorems.hex_d7.hex_e1.Thm_GlobalTheory_ProjSpace_gradedMap_apply
import Theorems.hex_08.hex_25.Thm_GlobalTheory_ProjSpace_isAffineOpen_chart
import Theorems.hex_a0.hex_d7.Thm_GlobalTheory_QCoh_Qcqs_appLinearBase_apply
import Theorems.hex_f3.hex_c6.Thm_GlobalTheory_QCoh_germLinear_apply
import Theorems.hex_7d.hex_4e.Thm_GlobalTheory_QCoh_resBasicOpen_apply
import Theorems.hex_1b.hex_0a.Thm_GlobalTheory_QCoh_resLinear_apply
import Theorems.hex_bc.hex_ec.Thm_GlobalTheory_TuplePoint_point_str
import Theorems.hex_01.hex_61.Thm_GlobalTheory_TuplePoint_valR_point_ratio
import Theorems.hex_9c.hex_e5.Thm_PositivityTheory_HtPt_Mf_xr_normal
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.ProjSpace.gradedMap_apply
attribute [local simp] GlobalTheory.QCoh.Qcqs.appLinearBase_apply
attribute [local simp] GlobalTheory.QCoh.germLinear_apply
attribute [local simp] GlobalTheory.QCoh.resBasicOpen_apply
attribute [local simp] GlobalTheory.QCoh.resLinear_apply


section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.XR
open scoped CategoryTheory.Obj
open GlobalTheory.ProjSpace GlobalTheory.Points GlobalTheory.TuplePoint
noncomputable section
namespace PositivityTheory.HtPt.Mf
attribute [local instance] MvPolynomial.gradedAlgebra
variable {X : Scheme.{0}} {Ω : Type} [Field Ω]
section
variable {o : Type} [CommRing o] [Algebra o Ω] {n : ℕ} {t : Fin (n + 1) → Ω} {ht : t ≠ 0}
  {ξ : Sp Ω ⟶ X} {i : X ⟶ PSpace o n}
private theorem valR_point_chart_aeval_ratio {o : Type} [CommRing o] [Algebra o Ω] {n : ℕ} {t : Fin (n + 1) → Ω}
    {ht : t ≠ 0} {c : Fin (n + 1)} (hc : t c ≠ 0) (P : MvPolynomial (Fin (n + 1)) o) :
    valR (point o t ht) (chart o n c) (MvPolynomial.aeval (ratio o n c) P) =
      MvPolynomial.aeval (fun j => t j / t c) P := by
  have htop : ⊤ ≤ point o t ht ⁻¹ᵁ chart o n c := by
    have h1 := valR_point_ratio (L := Ω) (o := o) (t := t) (ht := ht) hc c
    by_contra hne
    simp only [valR, dif_neg hne] at h1
    rw [div_self hc] at h1
    exact zero_ne_one h1
  induction P using MvPolynomial.induction_on with
  | C r =>
    rw [MvPolynomial.aeval_C, MvPolynomial.aeval_C, algebraMap_sections_eq, CommRingCat.hom_comp,
      RingHom.comp_apply]
    refine (valR_appLE (point o t ht) (PSpace.str o n) _ htop _).trans ?_
    rw [point_str, ← preimage_apply, Spec.preimage_map, CommRingCat.hom_ofHom]
  | add p q hp hq =>
    rw [map_add, map_add, valR_add _ _ htop, hp, hq]
  | mul_X p j hp =>
    rw [map_mul, map_mul, valR_mul _ _ htop, hp, MvPolynomial.aeval_X, MvPolynomial.aeval_X,
      valR_point_ratio hc j]
private theorem exists_valR_eq_iff_mem_adjoin_ratio [IsClosedImmersion i] (hi : ξ ≫ i = point o t ht) {c : Fin (n + 1)}
    (hc : t c ≠ 0) (a : Ω) :
    (∃ f : Γ(X, i ⁻¹ᵁ chart o n c), valR ξ (i ⁻¹ᵁ chart o n c) f = a) ↔
      a ∈ Algebra.adjoin o (Set.range fun j => t j / t c) := by
  have key : ∀ g : Γ(PSpace o n, chart o n c),
      valR ξ (i ⁻¹ᵁ chart o n c) ((i.app (chart o n c)).hom g) = valR (point o t ht) (chart o n c) g := by
    intro g
    rw [← valR_comp, hi]
  rw [Algebra.adjoin_range_eq_range_aeval, AlgHom.mem_range]
  constructor
  · rintro ⟨f, rfl⟩
    obtain ⟨g, rfl⟩ := i.app_surjective (chart o n c) (isAffineOpen_chart o n c) f
    obtain ⟨P, rfl⟩ := aeval_ratio_surjective o n c g
    exact ⟨P, by rw [key, valR_point_chart_aeval_ratio hc]⟩
  · rintro ⟨P, rfl⟩
    exact ⟨(i.app _).hom (MvPolynomial.aeval (ratio o n c) P), by rw [key, valR_point_chart_aeval_ratio hc]⟩
private theorem exists_valR_eq_iff_forall_inChart_mem_regAt [IsClosedImmersion i] (hξ : IsCptGen ξ)
    (hall : ∀ q : X, GlobalTheory.CompanionTheory.Ar.genPt ξ ⤳ q) (hi : ξ ≫ i = point o t ht) {c : Fin (n + 1)}
    (hc : t c ≠ 0) (a : Ω) :
    (∃ f : Γ(X, i ⁻¹ᵁ chart o n c), valR ξ (i ⁻¹ᵁ chart o n c) f = a) ↔
      ∀ p : Cpt ξ, InChart ξ t c p → a ∈ regAt ξ p := by
  have hinU : ∀ p : Cpt ξ, InChart ξ t c p ↔ p.1 ∈ i ⁻¹ᵁ chart o n c := fun p => inChart_iff hξ hi c p
  have hgU : GlobalTheory.CompanionTheory.Ar.genPt ξ ∈ i ⁻¹ᵁ chart o n c := by
    have h0 : ∀ b : Ω, b ∈ regAt ξ ⟨GlobalTheory.CompanionTheory.Ar.genPt ξ, specializes_refl _⟩ := by
      intro b
      obtain ⟨g, hg⟩ := hξ.bij.2 b
      refine ⟨g, ?_⟩
      have e : X.presheaf.stalkSpecializes (specializes_refl (GlobalTheory.CompanionTheory.Ar.genPt ξ)) = 𝟙 _ :=
        TopCat.Presheaf.stalkSpecializes_refl _ _
      have h3 := congrArg (fun φ => (φ ≫ Scheme.stalkClosedPointTo ξ).hom g) e
      simp only [Category.id_comp] at h3
      exact h3.trans hg
    exact (hinU ⟨_, specializes_refl _⟩).mp ⟨hc, fun j => h0 _⟩
  constructor
  · rintro ⟨f, rfl⟩ p hp
    exact ⟨_, genMap_germ_eq ξ p ((hinU p).mp hp) f⟩
  · intro hreg
    haveI hint : AlgebraicGeometry.IsIntegral X := (PositivityTheory.HtPt.Mf.xr_normal X Ω ξ hξ hall).1
    have hU : IsAffineOpen (i ⁻¹ᵁ chart o n c) := (isAffineOpen_chart o n c).preimage i
    haveI : Nonempty (i ⁻¹ᵁ chart o n c) := ⟨⟨_, hgU⟩⟩
    haveI := functionField_isFractionRing_of_isAffineOpen X _ hU
    let ψ : X.functionField →+* Ω :=
      (X.presheaf.stalkSpecializes (hall (genericPoint X)) ≫ Scheme.stalkClosedPointTo ξ).hom
    have hgpU : genericPoint X ∈ i ⁻¹ᵁ chart o n c :=
      (genericPoint_specializes (GlobalTheory.CompanionTheory.Ar.genPt ξ)).mem_open (i ⁻¹ᵁ chart o n c).isOpen hgU
    have hcompat : ∀ (x : X) (hx : x ∈ i ⁻¹ᵁ chart o n c) (f : Γ(X, i ⁻¹ᵁ chart o n c)),
        genMap ξ ⟨x, hall x⟩ ((X.presheaf.germ _ x hx).hom f) =
          ψ (algebraMap Γ(X, i ⁻¹ᵁ chart o n c) X.functionField f) := by
      intro x hx f
      have e1 : X.presheaf.germ _ x hx ≫ X.presheaf.stalkSpecializes (hall x) =
          X.presheaf.germ _ (GlobalTheory.CompanionTheory.Ar.genPt ξ) hgU := TopCat.Presheaf.germ_stalkSpecializes _ _ _
      have e2 : X.presheaf.germ _ (genericPoint X) hgpU ≫ X.presheaf.stalkSpecializes (hall (genericPoint X)) =
          X.presheaf.germ _ (GlobalTheory.CompanionTheory.Ar.genPt ξ) hgU := TopCat.Presheaf.germ_stalkSpecializes _ _ _
      have h1 : algebraMap Γ(X, i ⁻¹ᵁ chart o n c) X.functionField f =
          (X.presheaf.germ _ (genericPoint X) hgpU).hom f := rfl
      have h3 := congrArg (fun φ => (φ ≫ Scheme.stalkClosedPointTo ξ).hom f) e1
      have h4 := congrArg (fun φ => (φ ≫ Scheme.stalkClosedPointTo ξ).hom f) e2
      simp only [CommRingCat.hom_comp, RingHom.comp_apply] at h3 h4
      rw [h1]
      simp only [ψ, CommRingCat.hom_comp, RingHom.comp_apply]
      exact h3.trans h4.symm
    have hsurj : Function.Surjective ψ := by
      intro a'
      obtain ⟨g, rfl⟩ := hξ.bij.2 a'
      refine ⟨(X.presheaf.stalkSpecializes (genericPoint_specializes (GlobalTheory.CompanionTheory.Ar.genPt ξ))).hom g, ?_⟩
      have hc2 : X.presheaf.stalkSpecializes (genericPoint_specializes (GlobalTheory.CompanionTheory.Ar.genPt ξ)) ≫
          X.presheaf.stalkSpecializes (hall (genericPoint X)) = 𝟙 _ :=
        (TopCat.Presheaf.stalkSpecializes_comp _ _ _).trans (TopCat.Presheaf.stalkSpecializes_refl _ _)
      have h3 := congrArg (fun φ => (φ ≫ Scheme.stalkClosedPointTo ξ).hom g) hc2
      simp only [Category.id_comp, CommRingCat.hom_comp, RingHom.comp_apply] at h3
      simp only [ψ, CommRingCat.hom_comp, RingHom.comp_apply]
      exact h3
    obtain ⟨b, rfl⟩ := hsurj a
    have hb : b ∈ (⊥ : Subalgebra Γ(X, i ⁻¹ᵁ chart o n c) X.functionField) := by
      rw [← PrimeSpectrum.iInf_localization_eq_bot Γ(X, i ⁻¹ᵁ chart o n c) X.functionField,
        Algebra.mem_iInf]
      intro v
      have hyU : hU.fromSpec v ∈ i ⁻¹ᵁ chart o n c := by
        have hr := hU.range_fromSpec
        rw [Set.ext_iff] at hr
        exact (hr _).mp ⟨v, rfl⟩
      letI : Algebra Γ(X, i ⁻¹ᵁ chart o n c) (X.presheaf.stalk (hU.fromSpec v)) :=
        TopCat.Presheaf.algebra_section_stalk X.presheaf ⟨hU.fromSpec v, hyU⟩
      haveI hloc : IsLocalization v.asIdeal.primeCompl (X.presheaf.stalk (hU.fromSpec v)) :=
        hU.isLocalization_stalk' v hyU
      have hp : InChart ξ t c ⟨hU.fromSpec v, hall _⟩ := (hinU _).mpr hyU
      obtain ⟨g, hg⟩ : ∃ g : X.presheaf.stalk (hU.fromSpec v),
          genMap ξ ⟨hU.fromSpec v, hall _⟩ g = ψ b := RingHom.mem_range.mp (hreg _ hp)
      obtain ⟨⟨r, s⟩, rfl⟩ := IsLocalization.mk'_surjective v.asIdeal.primeCompl g
      have hspec := IsLocalization.mk'_spec (X.presheaf.stalk (hU.fromSpec v)) r s
      have hm := congrArg (genMap ξ ⟨hU.fromSpec v, hall _⟩) hspec
      rw [map_mul, hg] at hm
      have hr : algebraMap Γ(X, i ⁻¹ᵁ chart o n c) (X.presheaf.stalk (hU.fromSpec v)) r =
          (X.presheaf.germ _ _ hyU).hom r := rfl
      have hs' : algebraMap Γ(X, i ⁻¹ᵁ chart o n c) (X.presheaf.stalk (hU.fromSpec v)) s =
          (X.presheaf.germ _ _ hyU).hom s := rfl
      rw [hr, hs', hcompat _ hyU, hcompat _ hyU, ← map_mul] at hm
      have hb' := ψ.injective hm
      have hs0 : algebraMap Γ(X, i ⁻¹ᵁ chart o n c) X.functionField (s : Γ(X, i ⁻¹ᵁ chart o n c)) ≠ 0 := by
        rw [map_ne_zero_iff _ (IsFractionRing.injective Γ(X, i ⁻¹ᵁ chart o n c) X.functionField)]
        intro h0
        exact s.2 (by rw [h0]; exact v.asIdeal.zero_mem)
      refine ⟨r, s, s.2, ?_⟩
      rw [eq_mul_inv_iff_mul_eq₀ hs0, hb']
    obtain ⟨f, hf⟩ := Algebra.mem_bot.mp hb
    refine ⟨f, ?_⟩
    have e := genMap_germ_eq ξ ⟨_, hall (GlobalTheory.CompanionTheory.Ar.genPt ξ)⟩ hgU f
    exact (e.symm.trans (hcompat _ hgU f)).trans (congrArg ψ hf)
end
end PositivityTheory.HtPt.Mf
end
end

set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.XR
open scoped CategoryTheory.Obj
open GlobalTheory.ProjSpace GlobalTheory.Points GlobalTheory.TuplePoint
noncomputable section
open PositivityTheory PositivityTheory.HtPt PositivityTheory.HtPt.Mf
attribute [local instance] MvPolynomial.gradedAlgebra
variable {X : Scheme.{0}} {Ω : Type} [Field Ω]
variable {o : Type} [CommRing o] [Algebra o Ω] {n : ℕ} {t : Fin (n + 1) → Ω} {ht : t ≠ 0}
  {ξ : Sp Ω ⟶ X} {i : X ⟶ PSpace o n}
namespace PositivityTheory.HtPt.Mf
theorem _root_.solution [IsClosedImmersion i] (hξ : IsCptGen ξ) (hall : ∀ q : X, GlobalTheory.CompanionTheory.Ar.genPt ξ ⤳ q)
    (hi : ξ ≫ i = point o t ht) : CoordTie o ξ t := by
  refine ⟨hξ, fun p => ?_, fun c hc => ?_, fun c hc a => ?_⟩
  · obtain ⟨d, hd⟩ : ∃ d, p.1 ∈ i ⁻¹ᵁ chart o n d := by
      have hmem : i p.1 ∈ (⨆ d, chart o n d) := by
        rw [iSup_chart]
        trivial
      obtain ⟨d, hd⟩ := TopologicalSpace.Opens.mem_iSup.mp hmem
      exact ⟨d, hd⟩
    exact ⟨d, (inChart_iff hξ hi d p).mpr hd⟩
  · refine ⟨i ⁻¹ᵁ chart o n c, (isAffineOpen_chart o n c).preimage i, fun q => ⟨fun hq => ⟨hall q,
      (inChart_iff hξ hi c ⟨q, hall q⟩).mpr hq⟩, fun ⟨h, hin⟩ => (inChart_iff hξ hi c ⟨q, h⟩).mp hin⟩⟩
  · exact (exists_valR_eq_iff_mem_adjoin_ratio hi hc a).symm.trans (exists_valR_eq_iff_forall_inChart_mem_regAt hξ hall hi hc a)
end PositivityTheory.HtPt.Mf
