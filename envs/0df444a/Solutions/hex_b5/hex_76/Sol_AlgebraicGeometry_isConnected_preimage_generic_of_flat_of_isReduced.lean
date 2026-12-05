-- Prove2me | solution 1 for AlgebraicGeometry.isConnected_preimage_generic_of_flat_of_isReduced
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-01T22:10:38.368808+00:00
-- url     : https://prove2.me/submissions/8bfd6f83-28ec-4838-b3bb-acb6df1c7584

import Mathlib

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `AlgebraicGeometry.isConnected_preimage_generic_of_flat_of_isReduced`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false

universe u

open CategoryTheory AlgebraicGeometry Topology

private lemma q16or_exists_idem_lift {A : Type u} [CommRing A] (π : A)
    (hπ : ∀ a : A, π * a = 0 → a = 0) (hred : _root_.IsReduced (A ⧸ Ideal.span {π}))
    (e : Localization.Away π) (he : IsIdempotentElem e) :
    ∃ a : A, IsIdempotentElem a ∧ algebraMap A (Localization.Away π) a = e := by
  have hπnzd : π ∈ nonZeroDivisors A :=
    mem_nonZeroDivisors_iff.mpr ⟨hπ, fun x hx => hπ x (by rw [mul_comm]; exact hx)⟩
  have hinj : Function.Injective (algebraMap A (Localization.Away π)) :=
    IsLocalization.injective _ (Submonoid.powers_le.mpr hπnzd)
  have hunit : IsUnit (algebraMap A (Localization.Away π) π) :=
    IsLocalization.Away.algebraMap_isUnit π
  have key : ∀ m : ℕ,
      (∃ z : A, e * algebraMap A (Localization.Away π) π ^ (m + 1) =
        algebraMap A (Localization.Away π) z) →
      ∃ z : A, e * algebraMap A (Localization.Away π) π ^ m =
        algebraMap A (Localization.Away π) z := by
    rintro m ⟨z, hz⟩
    have hz2 : z * z = π ^ (m + 1) * z := by
      apply hinj
      rw [map_mul, map_mul, map_pow, ← hz]
      calc e * algebraMap A (Localization.Away π) π ^ (m + 1) *
            (e * algebraMap A (Localization.Away π) π ^ (m + 1))
          = (e * e) * algebraMap A (Localization.Away π) π ^ (m + 1) *
              algebraMap A (Localization.Away π) π ^ (m + 1) := by ring
        _ = algebraMap A (Localization.Away π) π ^ (m + 1) *
              (e * algebraMap A (Localization.Away π) π ^ (m + 1)) := by rw [he.eq]; ring
    have hzmem : z ∈ Ideal.span {π} := by
      have hnil : IsNilpotent (Ideal.Quotient.mk (Ideal.span {π}) z) := by
        refine ⟨2, ?_⟩
        rw [pow_two, ← map_mul, hz2, Ideal.Quotient.eq_zero_iff_mem]
        exact Ideal.mul_mem_right _ _
          (Ideal.mem_span_singleton.mpr (dvd_pow_self π (Nat.succ_ne_zero m)))
      exact Ideal.Quotient.eq_zero_iff_mem.mp (IsReduced.eq_zero _ hnil)
    obtain ⟨w, hw⟩ := Ideal.mem_span_singleton'.mp hzmem
    refine ⟨w, hunit.mul_right_cancel ?_⟩
    rw [mul_assoc, ← pow_succ, hz, ← hw, map_mul]
  have hall : ∀ m : ℕ,
      (∃ z : A, e * algebraMap A (Localization.Away π) π ^ m =
        algebraMap A (Localization.Away π) z) →
      ∃ z : A, e = algebraMap A (Localization.Away π) z := by
    intro m
    induction m with
    | zero =>
      rintro ⟨z, hz⟩
      exact ⟨z, by simpa using hz⟩
    | succ m ih => exact fun h => ih (key m h)
  obtain ⟨n, z, hz⟩ := IsLocalization.Away.surj π e
  obtain ⟨z, rfl⟩ := hall n ⟨z, hz⟩
  refine ⟨z, ?_, rfl⟩
  show z * z = z
  apply hinj
  rw [map_mul]
  exact he.eq

private lemma q16or_idem_disjoint {A : Type u} [CommRing A] {a : A} (ha : IsIdempotentElem a)
    {q : PrimeSpectrum A} (h1 : q ∈ (PrimeSpectrum.basicOpen a : Set (PrimeSpectrum A)))
    (h2 : q ∈ (PrimeSpectrum.basicOpen (1 - a) : Set (PrimeSpectrum A))) : False := by
  have h0 : a * (1 - a) = 0 := by rw [mul_sub, mul_one, ha.eq, sub_self]
  rcases q.isPrime.mem_or_mem (show a * (1 - a) ∈ q.asIdeal by rw [h0]; exact q.asIdeal.zero_mem)
    with h | h
  · exact (PrimeSpectrum.mem_basicOpen _ _).mp h1 h
  · exact (PrimeSpectrum.mem_basicOpen _ _).mp h2 h

private lemma q16or_mem_basicOpen_one_sub {A : Type u} [CommRing A] {a : A}
    (p : PrimeSpectrum A) (hp : p ∉ (PrimeSpectrum.basicOpen a : Set (PrimeSpectrum A))) :
    p ∈ (PrimeSpectrum.basicOpen (1 - a) : Set (PrimeSpectrum A)) := by
  rw [SetLike.mem_coe, PrimeSpectrum.mem_basicOpen]
  intro h1
  have hpa : a ∈ p.asIdeal := by
    by_contra hne
    exact hp ((PrimeSpectrum.mem_basicOpen _ _).mpr hne)
  exact p.isPrime.ne_top ((Ideal.eq_top_iff_one _).mpr (by simpa using p.asIdeal.add_mem h1 hpa))

private lemma q16or_spec_split {A : Type u} [CommRing A] (π : A)
    (hπ : ∀ a : A, π * a = 0 → a = 0) (hred : _root_.IsReduced (A ⧸ Ideal.span {π}))
    (C D : Set (PrimeSpectrum A)) (hC : IsOpen C) (hD : IsOpen D) (hCD : Disjoint C D)
    (hU : C ∪ D = (PrimeSpectrum.basicOpen π : Set (PrimeSpectrum A))) :
    ∃ a : A, IsIdempotentElem a ∧ C ⊆ (PrimeSpectrum.basicOpen a : Set (PrimeSpectrum A)) ∧
      D ⊆ (PrimeSpectrum.basicOpen (1 - a) : Set (PrimeSpectrum A)) := by
  have hrange : Set.range (PrimeSpectrum.comap (algebraMap A (Localization.Away π))) =
      (PrimeSpectrum.basicOpen π : Set (PrimeSpectrum A)) :=
    PrimeSpectrum.localization_away_comap_range (Localization.Away π) π
  have hcont : Continuous (PrimeSpectrum.comap (algebraMap A (Localization.Away π))) :=
    PrimeSpectrum.continuous_comap _
  have hS : IsClopen (PrimeSpectrum.comap (algebraMap A (Localization.Away π)) ⁻¹' C) := by
    refine ⟨?_, hC.preimage hcont⟩
    have hcompl : (PrimeSpectrum.comap (algebraMap A (Localization.Away π)) ⁻¹' C)ᶜ =
        PrimeSpectrum.comap (algebraMap A (Localization.Away π)) ⁻¹' D := by
      ext q
      have hq : PrimeSpectrum.comap (algebraMap A (Localization.Away π)) q ∈ C ∪ D := by
        rw [hU, ← hrange]
        exact ⟨q, rfl⟩
      constructor
      · intro h
        exact hq.resolve_left h
      · intro h hc
        exact hCD.ne_of_mem hc h rfl
    rw [← isOpen_compl_iff, hcompl]
    exact hD.preimage hcont
  obtain ⟨e, he, hSe⟩ := PrimeSpectrum.isClopen_iff.mp hS
  obtain ⟨a, ha, hae⟩ := q16or_exists_idem_lift π hπ hred e he
  refine ⟨a, ha, ?_, ?_⟩
  · intro p hp
    have hpr : p ∈ Set.range (PrimeSpectrum.comap (algebraMap A (Localization.Away π))) := by
      rw [hrange, ← hU]
      exact Or.inl hp
    obtain ⟨q, rfl⟩ := hpr
    have hq : q ∈ (PrimeSpectrum.basicOpen e : Set _) := by
      rw [← hSe]
      exact hp
    rw [SetLike.mem_coe, PrimeSpectrum.mem_basicOpen, PrimeSpectrum.comap_asIdeal, Ideal.mem_comap,
      hae]
    exact (PrimeSpectrum.mem_basicOpen _ _).mp hq
  · intro p hp
    have hpr : p ∈ Set.range (PrimeSpectrum.comap (algebraMap A (Localization.Away π))) := by
      rw [hrange, ← hU]
      exact Or.inr hp
    obtain ⟨q, rfl⟩ := hpr
    have hq : q ∉ (PrimeSpectrum.basicOpen e : Set _) := by
      rw [← hSe]
      intro hc
      exact hCD.ne_of_mem hc hp rfl
    have he' : e ∈ q.asIdeal := by
      by_contra hne
      exact hq ((PrimeSpectrum.mem_basicOpen _ _).mpr hne)
    rw [SetLike.mem_coe, PrimeSpectrum.mem_basicOpen, PrimeSpectrum.comap_asIdeal, Ideal.mem_comap,
      map_sub, map_one, hae]
    intro h1
    exact q.isPrime.ne_top ((Ideal.eq_top_iff_one _).mpr (by simpa using q.asIdeal.add_mem h1 he'))

private lemma q16or_closure_disjoint {X : Scheme.{u}} (π : Γ(X, ⊤))
    (hπ : ∀ U : X.Opens, IsAffineOpen U → ∀ a : Γ(X, U),
      X.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op π * a = 0 → a = 0)
    (hred : ∀ U : X.Opens, IsAffineOpen U →
      _root_.IsReduced (Γ(X, U) ⧸ Ideal.span {X.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op π}))
    (C D : Set X) (hC : IsOpen C) (hD : IsOpen D) (hCD : Disjoint C D)
    (hW : C ∪ D = (X.basicOpen π : Set X)) : Disjoint (closure C) (closure D) := by
  rw [Set.disjoint_left]
  intro x hxC hxD
  obtain ⟨_, ⟨U, hU, rfl⟩, hxU, -⟩ :=
    X.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ x) isOpen_univ
  replace hU : IsAffineOpen U := hU
  have : IsOpenImmersion hU.fromSpec := hU.isOpenImmersion_fromSpec
  have hemb : IsOpenEmbedding hU.fromSpec := hU.fromSpec.isOpenEmbedding
  have h3 : X.basicOpen (X.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op π) = U ⊓ X.basicOpen π :=
    X.basicOpen_res π _
  have hpre : hU.fromSpec ⁻¹' C ∪ hU.fromSpec ⁻¹' D =
      (PrimeSpectrum.basicOpen (X.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op π) :
        Set (PrimeSpectrum Γ(X, U))) := by
    rw [← Set.preimage_union, hW]
    have h2 : (hU.fromSpec ⁻¹' (X.basicOpen π : Set X)) =
        (hU.fromSpec ⁻¹ᵁ (U ⊓ X.basicOpen π) : Set (Spec Γ(X, U))) := by
      ext y
      have hyU : hU.fromSpec y ∈ (U : Set X) := by
        rw [← hU.range_fromSpec]
        exact ⟨y, rfl⟩
      exact ⟨fun h => ⟨hyU, h⟩, fun h => h.2⟩
    rw [h2, ← h3, hU.fromSpec_preimage_basicOpen]
    rfl
  obtain ⟨a, ha, hCa, hDa⟩ := q16or_spec_split _ (hπ U hU) (hred U hU)
    (hU.fromSpec ⁻¹' C) (hU.fromSpec ⁻¹' D) (hC.preimage hU.fromSpec.continuous)
    (hD.preimage hU.fromSpec.continuous) (hCD.preimage hU.fromSpec) hpre
  obtain ⟨p, rfl⟩ : x ∈ Set.range hU.fromSpec := by
    rw [hU.range_fromSpec]
    exact hxU
  by_cases hp : p ∈ (PrimeSpectrum.basicOpen a : Set (PrimeSpectrum Γ(X, U)))
  · have hO : IsOpen (hU.fromSpec '' (PrimeSpectrum.basicOpen a : Set (PrimeSpectrum Γ(X, U)))) :=
      hemb.isOpenMap _ (PrimeSpectrum.basicOpen a).isOpen
    have hdisj : Disjoint
        (hU.fromSpec '' (PrimeSpectrum.basicOpen a : Set (PrimeSpectrum Γ(X, U)))) D := by
      rw [Set.disjoint_left]
      rintro _ ⟨q, hq, rfl⟩ hqD
      exact q16or_idem_disjoint ha hq (hDa hqD)
    exact Set.disjoint_left.mp (hdisj.closure_right hO) ⟨p, hp, rfl⟩ hxD
  · have hp' : p ∈ (PrimeSpectrum.basicOpen (1 - a) : Set (PrimeSpectrum Γ(X, U))) :=
      q16or_mem_basicOpen_one_sub p hp
    have hO : IsOpen
        (hU.fromSpec '' (PrimeSpectrum.basicOpen (1 - a) : Set (PrimeSpectrum Γ(X, U)))) :=
      hemb.isOpenMap _ (PrimeSpectrum.basicOpen (1 - a)).isOpen
    have hdisj : Disjoint
        (hU.fromSpec '' (PrimeSpectrum.basicOpen (1 - a) : Set (PrimeSpectrum Γ(X, U)))) C := by
      rw [Set.disjoint_left]
      rintro _ ⟨q, hq, rfl⟩ hqC
      exact q16or_idem_disjoint ha (hCa hqC) hq
    exact Set.disjoint_left.mp (hdisj.closure_right hO) ⟨p, hp', rfl⟩ hxC

/-- Connected generic fibre from a reduced special fibre over a discrete valuation ring -/
theorem _root_.solution
    {R : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] (ϖ : R) (hϖ : Irreducible ϖ)
    {X : Scheme.{u}} (f : X ⟶ Spec (.of R)) [Flat f] [ConnectedSpace X]
    (hred : ∀ U : X.Opens, IsAffineOpen U →
      _root_.IsReduced (Γ(X, U) ⧸ Ideal.span {X.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op
        (f.appTop ((Scheme.ΓSpecIso (.of R)).inv ϖ))})) :
    _root_.IsConnected (f ⁻¹' {(⟨⊥, Ideal.isPrime_bot⟩ : PrimeSpectrum R)}) := by
  have hD' : ∀ p : PrimeSpectrum R, p = ⟨⊥, Ideal.isPrime_bot⟩ ↔
      p ∈ (PrimeSpectrum.basicOpen ϖ : Set (PrimeSpectrum R)) := by
    intro p
    rw [SetLike.mem_coe, PrimeSpectrum.mem_basicOpen]
    constructor
    · rintro rfl
      simpa using hϖ.ne_zero
    · intro hp
      ext1
      by_contra hne
      have hmax := p.isPrime.isMaximal hne
      rw [IsLocalRing.eq_maximalIdeal hmax] at hp
      exact hp ((IsLocalRing.mem_maximalIdeal _).mpr hϖ.not_isUnit)
  have hfib : f ⁻¹' {(⟨⊥, Ideal.isPrime_bot⟩ : PrimeSpectrum R)} =
      (X.basicOpen (f.appTop ((Scheme.ΓSpecIso (.of R)).inv ϖ)) : Set X) := by
    ext x
    refine Iff.trans ?_ (SetLike.ext_iff.mp
      (Scheme.preimage_basicOpen f ((Scheme.ΓSpecIso (.of R)).inv ϖ)) x)
    refine Iff.trans ?_ (SetLike.ext_iff.mp (basicOpen_eq_of_affine (R := .of R) ϖ) (f x)).symm
    exact hD' (f x)

  have hϖ'nzd : (Scheme.ΓSpecIso (.of R)).inv ϖ ∈ nonZeroDivisors Γ(Spec (.of R), ⊤) := by
    have hone : ∀ y : Γ(Spec (.of R), ⊤), y * (Scheme.ΓSpecIso (.of R)).inv ϖ = 0 → y = 0 := by
      intro y hy
      have h1 := congrArg (Scheme.ΓSpecIso (.of R)).hom hy
      rw [map_mul, Iso.inv_hom_id_apply, map_zero] at h1
      have hy0 : (Scheme.ΓSpecIso (.of R)).hom y = 0 :=
        (mul_eq_zero.mp h1).resolve_right hϖ.ne_zero
      have h2 := congrArg (Scheme.ΓSpecIso (.of R)).inv hy0
      rwa [Iso.hom_inv_id_apply, map_zero] at h2
    exact mem_nonZeroDivisors_iff.mpr ⟨fun y hy => hone y (by rw [mul_comm]; exact hy), hone⟩
  have hπ : ∀ U : X.Opens, IsAffineOpen U → ∀ a : Γ(X, U),
      X.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op
        (f.appTop ((Scheme.ΓSpecIso (.of R)).inv ϖ)) * a = 0 → a = 0 := by
    intro U hU a ha
    have hflat : (f.appLE ⊤ U le_top).hom.Flat :=
      HasRingHomProperty.appLE @Flat f inferInstance ⟨⊤, isAffineOpen_top _⟩ ⟨U, hU⟩ le_top
    let _ := (f.appLE ⊤ U le_top).hom.toAlgebra
    have : Module.Flat Γ(Spec (.of R), ⊤) Γ(X, U) := hflat
    have hreg := Module.Flat.isSMulRegular_of_nonZeroDivisors (M := Γ(X, U)) hϖ'nzd
    refine hreg ?_
    dsimp only
    rw [smul_zero, Algebra.smul_def]
    exact ha
  have hdense : ∀ x : X, x ∈ closure (f ⁻¹' {(⟨⊥, Ideal.isPrime_bot⟩ : PrimeSpectrum R)}) := by
    intro x
    obtain ⟨x', hx'x, hfx'⟩ := Flat.generalizingMap f
      ((PrimeSpectrum.le_iff_specializes (⟨⊥, Ideal.isPrime_bot⟩ : PrimeSpectrum R) (f x)).mp
        (show (⊥ : Ideal R) ≤ (f x).asIdeal from bot_le))
    exact closure_mono (Set.singleton_subset_iff.mpr
      (show x' ∈ f ⁻¹' {(⟨⊥, Ideal.isPrime_bot⟩ : PrimeSpectrum R)} from hfx'))
      (specializes_iff_mem_closure.mp hx'x)
  rw [hfib] at hdense ⊢
  obtain ⟨x₀⟩ := (inferInstance : Nonempty X)
  refine ⟨closure_nonempty_iff.mp ⟨x₀, hdense x₀⟩, ?_⟩
  intro u v hu hv hcover hu' hv'
  by_contra hne
  rw [Set.not_nonempty_iff_eq_empty] at hne
  have hCD : Disjoint ((X.basicOpen (f.appTop ((Scheme.ΓSpecIso (.of R)).inv ϖ)) : Set X) ∩ u)
      ((X.basicOpen (f.appTop ((Scheme.ΓSpecIso (.of R)).inv ϖ)) : Set X) ∩ v) := by
    rw [Set.disjoint_iff_inter_eq_empty, ← hne]
    ext y
    simp only [Set.mem_inter_iff]
    tauto
  have hW : (X.basicOpen (f.appTop ((Scheme.ΓSpecIso (.of R)).inv ϖ)) : Set X) ∩ u ∪
      (X.basicOpen (f.appTop ((Scheme.ΓSpecIso (.of R)).inv ϖ)) : Set X) ∩ v =
      (X.basicOpen (f.appTop ((Scheme.ΓSpecIso (.of R)).inv ϖ)) : Set X) := by
    rw [← Set.inter_union_distrib_left, Set.inter_eq_left.mpr hcover]
  have hdisj := q16or_closure_disjoint _ hπ hred _ _
    ((X.basicOpen _).isOpen.inter hu) ((X.basicOpen _).isOpen.inter hv) hCD hW
  have hunion : closure ((X.basicOpen (f.appTop ((Scheme.ΓSpecIso (.of R)).inv ϖ)) : Set X) ∩ u) ∪
      closure ((X.basicOpen (f.appTop ((Scheme.ΓSpecIso (.of R)).inv ϖ)) : Set X) ∩ v) =
      Set.univ := by
    rw [← closure_union, hW]
    exact Set.eq_univ_of_forall hdense
  have hcl : closure ((X.basicOpen (f.appTop ((Scheme.ΓSpecIso (.of R)).inv ϖ)) : Set X) ∩ u) =
      (closure ((X.basicOpen (f.appTop ((Scheme.ΓSpecIso (.of R)).inv ϖ)) : Set X) ∩ v))ᶜ := by
    ext y
    constructor
    · intro hy hy'
      exact hdisj.ne_of_mem hy hy' rfl
    · intro hy
      have hyu : y ∈ (Set.univ : Set X) := Set.mem_univ y
      rw [← hunion] at hyu
      exact hyu.resolve_right hy
  have hclopen : IsClopen
      (closure ((X.basicOpen (f.appTop ((Scheme.ΓSpecIso (.of R)).inv ϖ)) : Set X) ∩ u)) :=
    ⟨isClosed_closure, by rw [hcl]; exact isClosed_closure.isOpen_compl⟩
  rcases isClopen_iff.mp hclopen with h | h
  · obtain ⟨y, hy⟩ := hu'
    have := subset_closure hy
    rw [h] at this
    exact this
  · have h' := hdisj
    rw [h, Set.univ_disjoint] at h'
    obtain ⟨y, hy⟩ := hv'
    have := subset_closure hy
    rw [h'] at this
    exact this

end
