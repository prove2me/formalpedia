-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Flat.Descend.finiteRing_sq_sub_mul_sq_eq_of_card
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-02T09:39:14.995951+00:00
-- url     : https://prove2.me/submissions/8ddb7004-2937-4599-8ccb-6bbaa5d7f7b8

import Mathlib
import Definitions.hex_fd.hex_53.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_LevelSectionsExactKernelLocusOpen
import Definitions.hex_81.hex_50.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GenPtSpecializesOfSpecializes
import Definitions.hex_fc.hex_d8.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsUniqueSection
import Definitions.hex_1c.hex_ae.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GermStalkClosedPointToBaseChange
import Definitions.hex_1b.hex_ad.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LineLatticeGenericSectionsStatement
import Definitions.hex_e2.hex_35.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_AlgClosedTensorIsDomainStatement
import Definitions.hex_3e.hex_65.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_FlatBCSec
import Definitions.hex_3c.hex_44.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ProperModelGenericFibreCompare
import Theorems.hex_47.hex_a8.Thm_GlobalTheory_CompanionTheory_Ar_Flat_Descend_genFibre_of_field_point
import Theorems.hex_09.hex_0a.Thm_GlobalTheory_CompanionTheory_Ar_Flat_Descend_descent_core
import Theorems.hex_b0.hex_47.Thm_GlobalTheory_CompanionTheory_Ar_Flat_Descend_compat_base
import Theorems.hex_d2.hex_a6.Thm_GlobalTheory_CompanionTheory_Ar_Flat_Descend_chart
import Theorems.hex_88.hex_e4.Thm_GlobalTheory_CompanionTheory_Ar_Flat_OrderAt_ne_zero
import Theorems.hex_12.hex_0d.Thm_GlobalTheory_CompanionTheory_Ar_Flat_cpt_open_integral
import Theorems.hex_8d.hex_9a.Thm_GlobalTheory_CompanionTheory_Ar_Flat_pull_reg_and_gen
import Theorems.hex_95.hex_70.Thm_GlobalTheory_T_alg_closed_tensor_isDomain
import Theorems.hex_12.hex_73.Thm_GlobalTheory_T_line_lattice_generic_sections
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Flat TensorProduct
set_option backward.isDefEq.respectTransparency false
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Flat GlobalTheory.CompanionTheory.Ar.Flat.Descend
open ReciprocityTheory.ChartRestriction.G.DVR.FlatBC
namespace GlobalTheory.CompanionTheory.Ar.Flat.Descend
theorem _root_.solution (X : Scheme.{0}) (Ω : Type) [Field Ω] (ξ : Spec (CommRingCat.of Ω) ⟶ X) [CharZero Ω]
    (O : Type) [CommRing O] [IsDomain O] [Algebra O Ω] (s : X ⟶ Spec (CommRingCat.of O))
    [IsNoetherianRing O] [IsProper s]
    (X' : Scheme.{0}) (Ω' : Type) [Field Ω'] (ξ' : Spec (CommRingCat.of Ω') ⟶ X') (f : X' ⟶ X)
    (i : Ω →+* Ω') (C : Type) [Field C] [Algebra O C] [Algebra C Ω'] (s' : X' ⟶ Spec (CommRingCat.of C))
    (K : Type) [Field K] [Algebra O K] [IsFractionRing O K] [Algebra K Ω] [IsScalarTower O K Ω]
    [Algebra K C] [IsScalarTower O K C]
    (h1 : ξ ≫ s = Spec.map (CommRingCat.ofHom (algebraMap O Ω)))
    (hO : Function.Injective (algebraMap O Ω))
    (hOC : Function.Injective (algebraMap O C))
    (hpb : IsPullback f s' s (Spec.map (CommRingCat.ofHom (algebraMap O C))))
    (h2 : ξ' ≫ s' = Spec.map (CommRingCat.ofHom (algebraMap C Ω')))
    (hdom : Dominates ξ' ξ f i) (hg : IsCptGen ξ) (hg' : IsCptGen ξ') (hcc : ConstClosed O Ω)
    (L : Lat ξ Ω) (t' : Ω') (hVB : L.IsVBOn (genFibre O ξ) 1 ⊤)
    (hgen : ∀ p' : Cpt ξ', (L.pull ξ' f i.toAddMonoidHom).IsGenAt p' t') :
    ∃ (t : Ω) (c : C), (∀ p ∈ genFibre O ξ, L.IsGenAt p t) ∧ t' = algebraMap C Ω' c * i t := by
  classical
  have hcomp0 := compat_base h1 hpb.w h2 hdom
  have hcomp : ∀ k : K, i (algebraMap K Ω k) = algebraMap C Ω' (algebraMap K C k) := by
    intro k
    have : i.comp (algebraMap K Ω) = (algebraMap C Ω').comp (algebraMap K C) := by
      apply IsLocalization.ringHom_ext (nonZeroDivisors O)
      ext o
      simp only [RingHom.comp_apply]
      rw [← IsScalarTower.algebraMap_apply O K Ω, ← IsScalarTower.algebraMap_apply O K C]
      exact hcomp0 o
    exact congrArg (fun g => g k) this
  obtain ⟨φ, hφ⟩ : ∃ φ : Ω ⊗[K] C →+* Ω', ∀ a c, φ (a ⊗ₜ[K] c) = i a * algebraMap C Ω' c := by
    letI : Algebra K Ω' := ((algebraMap C Ω').comp (algebraMap K C)).toAlgebra
    let fΩ : Ω →ₐ[K] Ω' := { i with commutes' := fun k => hcomp k }
    let fC : C →ₐ[K] Ω' := { algebraMap C Ω' with commutes' := fun k => rfl }
    exact ⟨(Algebra.TensorProduct.productMap fΩ fC).toRingHom, fun a c => by simp [fΩ, fC]⟩
  haveI : CharZero K := ((algebraMap K Ω).charZero_iff (algebraMap K Ω).injective).2 inferInstance

  have hfrac : ∀ (x y : O) (a b : Ω), y ≠ 0 → a * algebraMap O Ω y = algebraMap O Ω x * b →
      a = algebraMap K Ω (algebraMap O K x / algebraMap O K y) * b := by
    intro x y a b hy e
    have hy' : algebraMap O Ω y ≠ 0 := fun h => hy (hO (h.trans (map_zero _).symm))
    rw [map_div₀, ← IsScalarTower.algebraMap_apply, ← IsScalarTower.algebraMap_apply, div_mul_eq_mul_div,
      eq_div_iff hy', e]
  haveI hT : IsDomain (Ω ⊗[K] C) := GlobalTheory.T.alg_closed_tensor_isDomain K Ω C (fun a ha => by
    obtain ⟨x, y, hy, e⟩ := hcc a ((IsFractionRing.isAlgebraic_iff O K Ω).2 ha)
    exact ⟨algebraMap O K x / algebraMap O K y, by
      have := hfrac x y a 1 hy (by rw [e, mul_one])
      rw [mul_one] at this
      exact this.symm⟩)
  haveI : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian s
  haveI : LocallyOfFiniteType s' :=
    MorphismProperty.of_isPullback (P := @LocallyOfFiniteType) hpb inferInstance
  haveI : IsLocallyNoetherian X' := LocallyOfFiniteType.isLocallyNoetherian s'
  obtain ⟨Z, hZ, -, -⟩ := cpt_open_integral X Ω ξ hg
  have hfib : ∀ (q' : X') (h : genPt ξ ⤳ f q'), (⟨f q', h⟩ : Cpt ξ) ∈ genFibre O ξ :=
    genFibre_of_field_point X Ω ξ O s h1 X' C s' f hOC hpb.w
  have hchart : ∀ p : {p : Cpt ξ // p ∈ genFibre O ξ}, ∃ (e : Ω) (W : X.Opens), e ≠ 0 ∧ IsAffineOpen W ∧
      p.1.1 ∈ W ∧ (∀ q ∈ W, genPt ξ ⤳ q) ∧ (∀ q ∈ genFibre O ξ, q.1 ∈ W → L.IsGenAt q e) := by
    rintro ⟨p, hp⟩
    obtain ⟨U, hU, b, -, hb⟩ := hVB p hp
    have hm : p.1 ∈ U ⊓ Z := ⟨hU, (hZ p.1).2 p.2⟩
    obtain ⟨W, hW, hpW, hWle⟩ := TopologicalSpace.Opens.isBasis_iff_nbhd.1 X.isBasis_affineOpens hm
    have hr : Set.range b = {b 0} := by
      ext x
      simp [Fin.exists_fin_one, eq_comm]
    refine ⟨b 0, W, (hb p hp hU).1.ne_zero 0, hW, hpW, fun q hq => (hZ q).1 (hWle hq).2, fun q hq hqW => ?_⟩
    have hf := hb q hq (hWle hqW).1
    exact ⟨hf.1.ne_zero 0, by rw [hf.2, hr]⟩
  choose e W he hW hpW hWZ hWL using hchart
  have hne : ∀ p, genPt ξ ∈ W p := fun p => p.1.2.mem_open (W p).isOpen (hpW p)
  have hcharts := fun p => chart X Ω ξ O s X' Ω' ξ' f i C s' K h1 hpb h2 hdom hg hg' φ hφ (W p) (hW p)
    (hWZ p) (hne p)
  have hgen_e : ∀ p (q' : Cpt ξ'), f q'.1 ∈ W p → (L.pull ξ' f i.toAddMonoidHom).IsGenAt q' (i (e p)) := by
    intro p q' hq
    obtain ⟨h, -, H⟩ := pull_reg_and_gen X Ω ξ X' Ω' ξ' f i hdom q'
    exact H L (e p) (hWL p _ (hfib q'.1 h) hq)
  have ht0 : t' ≠ 0 := (hgen ⟨genPt ξ', specializes_rfl⟩).1
  have hei : ∀ p, i (e p) ≠ 0 := fun p => (map_ne_zero i).2 (he p)
  have hunit : ∀ p (q' : Cpt ξ'), f q'.1 ∈ W p → unitAt ξ' q' (t' / i (e p)) := by
    intro p q' hq
    have a := hgen q'
    have b := hgen_e p q' hq
    obtain ⟨u, hu, hut⟩ := ZUnit.exists_of_span_eq a.1 (a.2.symm.trans b.2)
    have e1 : t' / i (e p) = u := by
      rw [hut, smul_eq_mul, mul_div_cancel_right₀ _ (hei p)]
    rw [e1]
    exact hu
  have hx := fun p => (hcharts p).2.2 (t' / i (e p)) (fun q' hq => (hunit p q' hq).2.1)
  have hy := fun p => (hcharts p).2.2 (i (e p) / t') (fun q' hq => by
    have := (hunit p q' hq).2.2
    rwa [inv_div] at this)
  choose x hxφ hxm using hx
  choose y hyφ hym using hy
  have hφs : ∀ (a : Ω) (z : Ω ⊗[K] C), φ (a • z) = i a * φ z := by
    intro a z
    rw [Algebra.smul_def, map_mul, Algebra.TensorProduct.algebraMap_apply, hφ]
    simp
  have hfg : f (genPt ξ') = genPt ξ := hdom.map_genPt
  let p₀ : {p : Cpt ξ // p ∈ genFibre O ξ} := ⟨⟨f (genPt ξ'), by rw [hfg]⟩, hfib _ _⟩
  have hinj : Function.Injective φ := (hcharts p₀).2.1
  have hτφ : φ (e p₀ • x p₀) = t' := by
    rw [hφs, hxφ]
    field_simp [hei p₀]
  have hυφ : φ ((e p₀)⁻¹ • y p₀) = t'⁻¹ := by
    rw [hφs, hyφ, map_inv₀]
    field_simp [hei p₀, ht0]
  have hK : ∀ (p : {p : Cpt ξ // p ∈ genFibre O ξ}) k, algebraMap K Ω k ∈ regAt ξ p.1 := by
    intro p k
    obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := O) k
    have hb0 : b ≠ 0 := nonZeroDivisors.ne_zero hb
    have hreg : ∀ o : O, algebraMap O Ω o ∈ regAt ξ p.1 := by
      intro o
      by_cases ho : o = 0
      · rw [ho, map_zero]; exact zero_mem _
      · exact (p.2 o ho).2.1
    rw [map_div₀, ← IsScalarTower.algebraMap_apply, ← IsScalarTower.algebraMap_apply, div_eq_mul_inv]
    exact mul_mem (hreg a) (p.2 b hb0).2.2
  have hLt : ∀ (t : Ω), t ≠ 0 → (∀ p : {p : Cpt ξ // p ∈ genFibre O ξ}, t / e p ∈ regAt ξ p.1 ∧ e p / t ∈ regAt ξ p.1) →
      ∀ p ∈ genFibre O ξ, L.IsGenAt p t := by
    intro t ht hr p hp
    have hpe := hWL ⟨p, hp⟩ p hp (hpW ⟨p, hp⟩)
    refine ⟨ht, hpe.2.trans ?_⟩
    obtain ⟨r1, r2⟩ := hr ⟨p, hp⟩
    have he' := he ⟨p, hp⟩
    apply le_antisymm <;> rw [Submodule.span_singleton_le_iff_mem, Submodule.mem_span_singleton]
    · exact ⟨⟨_, r2⟩, by show e ⟨p, hp⟩ / t * t = _; field_simp⟩
    · exact ⟨⟨_, r1⟩, by show t / e ⟨p, hp⟩ * e ⟨p, hp⟩ = _; field_simp⟩
  obtain ⟨t, c, ht, hr, hτ⟩ := descent_core (K := K) (C := C) (fun p : {p : Cpt ξ // p ∈ genFibre O ξ} => regAt ξ p.1)
    hK e he (e p₀ • x p₀) ((e p₀)⁻¹ • y p₀) (hinj (by rw [map_mul, hτφ, hυφ, map_one, mul_inv_cancel₀ ht0]))
    x y
    (fun p => AddSubmonoid.closure_mono (by
      rintro _ ⟨a, c, ha, rfl⟩
      exact ⟨a, ha p.1 (hpW p), c, rfl⟩) (hxm p))
    (fun p => AddSubmonoid.closure_mono (by
      rintro _ ⟨a, c, ha, rfl⟩
      exact ⟨a, ha p.1 (hpW p), c, rfl⟩) (hym p))
    (fun p => hinj (by rw [hτφ, hφs, hxφ]; field_simp [hei p]))
    (fun p => hinj (by rw [hφs, hυφ, hyφ]; field_simp [hei p, ht0]))
    (fun a ha hreg => by
      obtain ⟨u, v, hv, ee⟩ := (GlobalTheory.T.line_lattice_generic_sections X Ω ξ O s h1 hO hg hcc
        (fun p => Submodule.span (regAt ξ p) {1}) 1 (fun p _ => ⟨one_ne_zero, rfl⟩) a).1
        (fun p hp => Submodule.mem_span_singleton.2 ⟨⟨a, hreg ⟨p, hp⟩⟩, mul_one a⟩)
      have := hfrac u v a 1 hv ee
      rw [mul_one] at this
      exact ⟨_, this⟩)
    (fun t ht hr u hu => by
      have hLt' := hLt t ht hr
      obtain ⟨a, b, hb, ee⟩ := (GlobalTheory.T.line_lattice_generic_sections X Ω ξ O s h1 hO hg hcc L t hLt' u).1 (fun p hp => by
        have hpe := hWL ⟨p, hp⟩ p hp (hpW ⟨p, hp⟩)
        rw [hpe.2]
        exact Submodule.mem_span_singleton.2 ⟨⟨_, hu ⟨p, hp⟩⟩, by
          show u / e ⟨p, hp⟩ * e ⟨p, hp⟩ = u
          field_simp [he ⟨p, hp⟩]⟩)
      exact ⟨_, hfrac a b u t hb ee⟩)
  refine ⟨t, c, hLt t ht hr, ?_⟩
  have := congrArg φ hτ
  rw [hτφ, hφ] at this
  rw [this, mul_comm]
end GlobalTheory.CompanionTheory.Ar.Flat.Descend
