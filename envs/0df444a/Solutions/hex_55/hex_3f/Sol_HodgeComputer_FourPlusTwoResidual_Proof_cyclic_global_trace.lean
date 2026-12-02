-- Prove2me | solution 1 for HodgeComputer.FourPlusTwoResidual.Proof.cyclic_global_trace
-- status  : ACCEPTED   (prove)
-- author  : @benediamond
-- created : 2026-12-02T16:18:06.784496+00:00
-- url     : https://prove2.me/submissions/fd794b96-a664-49e6-bab0-ede178d2635c

import Definitions.hex_21.hex_52.Def_HodgeComputerFPT_Cyclic_W16Helper
import Definitions.hex_0c.hex_14.Def_HodgeComputerFPT_Cyclic_W16Charts

set_option autoImplicit false

noncomputable section

open scoped BigOperators
open CategoryTheory AlgebraicGeometry Opposite TopologicalSpace HodgeComputer.CechDeRham

namespace FptCyclicHomotopy

universe u

section GlobalTraceProof

variable {K : Type u} [Field K] [CharZero K]

private lemma etale_tr_equiv_val (ζ : K) (hζ : ζ ^ 2 + ζ + 1 = 0)
    {A : Type u} [CommRing A] [Algebra K A] {h : A}
    (hu : IsUnit h) (p : ℕ) (a : deRhamModule K A p) :
    (etale_tr_equiv hu ζ hζ p a).1 = deRhamMap (CubicExt.ofBase (K := K) (h := h)) p a := rfl

private lemma smooth_tr_equiv_val (ζ : K) (hζ : ζ ^ 2 + ζ + 1 = 0)
    {A : Type u} [CommRing A] [Algebra K A] {h : A} {r : ℕ}
    (D : SmoothCoordData K A h r) (p : ℕ) (a : deRhamModule K A p) :
    (smooth_tr_equiv D ζ hζ p a).1 = deRhamMap (CubicExt.ofBase (K := K) (h := h)) p a := rfl

omit [CharZero K] in
private lemma pullbackChainMap_comp_eq_of_hom {X Y : Scheme.{u}}
    {sX : X ⟶ Spec (CommRingCat.of K)} {sY : Y ⟶ Spec (CommRingCat.of K)}
    {π : X ⟶ Y} {ω : X ⟶ X} (hπs : π ≫ sY = sX) (hωs : ω ≫ sX = sX) (hωπ : ω ≫ π = π)
    (U : FinAffineCover Y) (V : FinAffineCover X)
    (ρ : Fin V.m → Fin U.m)
    (hVπ : ∀ i : Fin V.m, V.open_ i ≤ π ⁻¹ᵁ U.open_ (ρ i))
    (hVω : ∀ i : Fin V.m, V.open_ i ≤ ω ⁻¹ᵁ V.open_ i) :
    (pullbackChainMap hωs V V id hVω).comp (pullbackChainMap hπs V U ρ hVπ) =
      pullbackChainMap hπs V U ρ hVπ := by
  have hcomp := pullbackChainMap_comp hωs hπs V V U id hVω ρ hVπ
  rw [hcomp]
  apply KChainMap.ext; intro n; cases n with
  | negSucc _ => exact LinearMap.ext fun _ => rfl
  | ofNat m =>
    refine LinearMap.ext fun c => ?_
    funext p q h α
    have hcongr : ∀ {f g : X ⟶ Y} (hfg : f = g) (hsf : f ≫ sY = sX) (hsg : g ≫ sY = sX)
        (hle_f : V.inter α ≤ f ⁻¹ᵁ U.inter (ρ ∘ α)) (hle_g : V.inter α ≤ g ⁻¹ᵁ U.inter (ρ ∘ α)),
        deRhamMap (secPullback hsf hle_f) p (c p q h (ρ ∘ α)) =
          deRhamMap (secPullback hsg hle_g) p (c p q h (ρ ∘ α)) := by
      intro f g hfg; subst hfg; intro _ _ _ _; rfl
    exact hcongr hωπ _ _ _ _

omit [CharZero K] in
private lemma deRham_eigen1_bijective_of_algEquiv {A₀ B₀ A₁ B₁ : Type u}
    [CommRing A₀] [CommRing B₀] [CommRing A₁] [CommRing B₁]
    [Algebra K A₀] [Algebra K B₀] [Algebra K A₁] [Algebra K B₁]
    (eA : A₀ ≃ₐ[K] A₁) (eB : B₀ ≃ₐ[K] B₁)
    (π₀ : A₀ →ₐ[K] B₀) (π₁ : A₁ →ₐ[K] B₁) (ω₀ : B₀ →ₐ[K] B₀) (ω₁ : B₁ →ₐ[K] B₁)
    (hpi : eB.toAlgHom.comp π₀ = π₁.comp eA.toAlgHom)
    (hω : eB.toAlgHom.comp ω₀ = ω₁.comp eB.toAlgHom)
    (p : ℕ)
    (hmem₀ : ∀ a : deRhamModule K A₀ p, deRhamMap π₀ p a ∈ eigenSubmodule (deRhamComplex K B₀) (deRhamComplexMap ω₀) 1 (Int.ofNat p))
    (hmem₁ : ∀ a : deRhamModule K A₁ p, deRhamMap π₁ p a ∈ eigenSubmodule (deRhamComplex K B₁) (deRhamComplexMap ω₁) 1 (Int.ofNat p))
    (hbij₀ : Function.Bijective (fun a : deRhamModule K A₀ p => (⟨deRhamMap π₀ p a, hmem₀ a⟩ :
      eigenSubmodule (deRhamComplex K B₀) (deRhamComplexMap ω₀) 1 (Int.ofNat p)))) :
    Function.Bijective (fun a : deRhamModule K A₁ p => (⟨deRhamMap π₁ p a, hmem₁ a⟩ :
      eigenSubmodule (deRhamComplex K B₁) (deRhamComplexMap ω₁) 1 (Int.ofNat p))) := by
  have hdeRham_bij : ∀ {R S : Type u} [CommRing R] [CommRing S] [Algebra K R] [Algebra K S]
      (e : R ≃ₐ[K] S), Function.Bijective (deRhamMap e.toAlgHom p) := by
    intro R S _ _ _ _ e
    refine ⟨fun x y hxy => ?_, fun z => ⟨deRhamMap e.symm.toAlgHom p z, ?_⟩⟩
    · have h1 := congrArg (deRhamMap e.symm.toAlgHom p) hxy
      rw [← LinearMap.comp_apply, ← LinearMap.comp_apply, ← deRhamMap_comp] at h1
      have hid : e.symm.toAlgHom.comp e.toAlgHom = AlgHom.id K R := by ext a; exact e.symm_apply_apply a
      rw [hid, deRhamMap_id, LinearMap.id_apply, LinearMap.id_apply] at h1
      exact h1
    · rw [← LinearMap.comp_apply, ← deRhamMap_comp]
      have hid : e.toAlgHom.comp e.symm.toAlgHom = AlgHom.id K S := by ext a; exact e.apply_symm_apply a
      rw [hid, deRhamMap_id, LinearMap.id_apply]
  have hdeRham_eA_bij := hdeRham_bij eA
  have hdeRham_eB_bij := hdeRham_bij eB
  constructor
  · intro x y hxy
    have hval : deRhamMap π₁ p x = deRhamMap π₁ p y := congrArg Subtype.val hxy
    obtain ⟨x0, rfl⟩ := hdeRham_eA_bij.2 x
    obtain ⟨y0, rfl⟩ := hdeRham_eA_bij.2 y
    rw [← LinearMap.comp_apply, ← LinearMap.comp_apply, ← deRhamMap_comp, ← hpi,
        deRhamMap_comp, LinearMap.comp_apply, LinearMap.comp_apply] at hval
    have heq0 := hdeRham_eB_bij.1 hval
    have heq1 : (⟨deRhamMap π₀ p x0, hmem₀ x0⟩ :
        eigenSubmodule (deRhamComplex K B₀) (deRhamComplexMap ω₀) 1 (Int.ofNat p)) =
      ⟨deRhamMap π₀ p y0, hmem₀ y0⟩ := Subtype.ext heq0
    rw [hbij₀.1 heq1]
  · rintro ⟨z, hz⟩
    obtain ⟨z0, rfl⟩ := hdeRham_eB_bij.2 z
    have hz1 : deRhamMap ω₁ p (deRhamMap eB.toAlgHom p z0) = deRhamMap eB.toAlgHom p z0 := by
      have h1 := (mem_eigenSubmodule_iff (deRhamComplex K B₁) (deRhamComplexMap ω₁) 1 (Int.ofNat p) _).mp hz
      change deRhamMap ω₁ p (deRhamMap eB.toAlgHom p z0) = (1 : K) • deRhamMap eB.toAlgHom p z0 at h1
      rwa [one_smul] at h1
    have hz0_eig : (z0 : (deRhamComplex K B₀).obj (Int.ofNat p)) ∈
        eigenSubmodule (deRhamComplex K B₀) (deRhamComplexMap ω₀) 1 (Int.ofNat p) := by
      refine (mem_eigenSubmodule_iff (deRhamComplex K B₀) (deRhamComplexMap ω₀) 1 (Int.ofNat p) z0).mpr ?_
      change deRhamMap ω₀ p z0 = (1 : K) • z0
      rw [one_smul]
      apply hdeRham_eB_bij.1
      rw [← LinearMap.comp_apply, ← deRhamMap_comp, hω, deRhamMap_comp, LinearMap.comp_apply]
      exact hz1
    obtain ⟨a0, ha0⟩ := hbij₀.2 ⟨z0, hz0_eig⟩
    have ha0' : deRhamMap π₀ p a0 = z0 := congrArg Subtype.val ha0
    refine ⟨deRhamMap eA.toAlgHom p a0, Subtype.ext ?_⟩
    change deRhamMap π₁ p (deRhamMap eA.toAlgHom p a0) = deRhamMap eB.toAlgHom p z0
    rw [← LinearMap.comp_apply, ← deRhamMap_comp, ← hpi, deRhamMap_comp, LinearMap.comp_apply, ha0']

omit [CharZero K] in
private lemma deRham_eigen1_bijective_of_equiv {A A₁ B₁ : Type u}
    [CommRing A] [CommRing A₁] [CommRing B₁] [Algebra K A] [Algebra K A₁] [Algebra K B₁]
    {h : A} (ζ : K) (hζ : ζ ^ 2 + ζ + 1 = 0) (p : ℕ)
    (eLoc : deRhamModule K A p ≃ₗ[K]
      eigenSubmodule (deRhamComplex K (CubicExt h)) (deckDeRhamChain ζ hζ) 1 (Int.ofNat p))
    (heLoc_val : ∀ a, (eLoc a).1 = deRhamMap (CubicExt.ofBase (K := K) (h := h)) p a)
    (eA : A ≃ₐ[K] A₁) (eB : CubicExt h ≃ₐ[K] B₁)
    (π₁ : A₁ →ₐ[K] B₁) (ω₁ : B₁ →ₐ[K] B₁)
    (hpi : eB.toAlgHom.comp (CubicExt.ofBase (K := K) (h := h)) = π₁.comp eA.toAlgHom)
    (hω : eB.toAlgHom.comp (CubicExt.deckAut ζ (zeta_cube hζ)).toAlgHom = ω₁.comp eB.toAlgHom)
    (hmem : ∀ η : deRhamModule K A₁ p,
      deRhamMap π₁ p η ∈ eigenSubmodule (deRhamComplex K B₁) (deRhamComplexMap ω₁) 1 (Int.ofNat p)) :
    Function.Bijective (fun η : deRhamModule K A₁ p =>
      (⟨deRhamMap π₁ p η, hmem η⟩ :
        eigenSubmodule (deRhamComplex K B₁) (deRhamComplexMap ω₁) 1 (Int.ofNat p))) := by
  refine deRham_eigen1_bijective_of_algEquiv eA eB (CubicExt.ofBase (K := K) (h := h)) π₁
    (CubicExt.deckAut ζ (zeta_cube hζ)).toAlgHom ω₁ hpi hω p
    (fun a => by rw [← heLoc_val a]; exact (eLoc a).2)
    hmem
    ⟨fun x y hxy => eLoc.injective (Subtype.ext (by
        rw [heLoc_val, heLoc_val]; exact congrArg Subtype.val hxy)),
      fun ⟨z, hz⟩ => let ⟨a, ha⟩ := eLoc.surjective ⟨z, hz⟩
        ⟨a, Subtype.ext ((heLoc_val a).symm.trans (congrArg Subtype.val ha))⟩⟩

omit [CharZero K] in
private lemma pullbackChainMap_eigen1_bijective {X Y : Scheme.{u}}
    {sX : X ⟶ Spec (CommRingCat.of K)} {sY : Y ⟶ Spec (CommRingCat.of K)}
    {π : X ⟶ Y} {ω : X ⟶ X} (hπs : π ≫ sY = sX) (hωs : ω ≫ sX = sX)
    (hωπ : ω ≫ π = π)
    (U : FinAffineCover Y) (V : FinAffineCover X)
    (ρ : Fin V.m → Fin U.m) (ρInv : Fin U.m → Fin V.m)
    (hleft : ∀ i, ρInv (ρ i) = i) (hright : ∀ j, ρ (ρInv j) = j)
    (hπ : ∀ i : Fin V.m, V.open_ i ≤ π ⁻¹ᵁ U.open_ (ρ i))
    (hω : ∀ i : Fin V.m, V.open_ i ≤ ω ⁻¹ᵁ V.open_ i)
    (hωπ_chain : (pullbackChainMap hωs V V id hω).comp (pullbackChainMap hπs V U ρ hπ) =
      pullbackChainMap hπs V U ρ hπ)
    (hloc : ∀ (q : ℕ) (α : Fin (q + 1) → Fin V.m) (p : ℕ),
      let π_α := secPullback hπs (opensInter_le_preimage V U π ρ hπ α)
      let ω_α := secPullback hωs (opensInter_le_preimage V V ω id hω α)
      ∀ hmem : ∀ η : deRhamSec sY (U.inter (ρ ∘ α)) p,
          deRhamMap π_α p η ∈ eigenSubmodule (deRhamComplex K (Sec sX (V.inter α)))
            (deRhamComplexMap ω_α) 1 (Int.ofNat p),
        Function.Bijective (fun η : deRhamSec sY (U.inter (ρ ∘ α)) p =>
          (⟨deRhamMap π_α p η, hmem η⟩ :
            eigenSubmodule (deRhamComplex K (Sec sX (V.inter α)))
              (deRhamComplexMap ω_α) 1 (Int.ofNat p))))
    (n : ℤ) :
    Function.Bijective (fun c : (cechDeRhamComplex sY U).obj n =>
      (⟨(pullbackChainMap hπs V U ρ hπ).f n c,
        (mem_eigenSubmodule_iff _ (pullbackChainMap hωs V V id hω) 1 n _).mpr (by
          rw [one_smul]
          exact LinearMap.congr_fun (congrArg (fun φ => φ.f n) hωπ_chain) c)⟩ :
        (eigenComplex (cechDeRhamComplex sX V) (pullbackChainMap hωs V V id hω) 1).obj n)) := by
  cases n with
  | negSucc _ =>
    refine ⟨fun x y _ => show (x : PUnit) = (y : PUnit) from rfl,
      fun y => ⟨(PUnit.unit : PUnit), Subtype.ext (show (_ : PUnit) = (y.1 : PUnit) from rfl)⟩⟩
  | ofNat m =>
    have hmem_loc : ∀ (q : ℕ) (α : Fin (q + 1) → Fin V.m) (p : ℕ) (η : deRhamSec sY (U.inter (ρ ∘ α)) p),
        deRhamMap (secPullback hπs (opensInter_le_preimage V U π ρ hπ α)) p η ∈
          eigenSubmodule (deRhamComplex K (Sec sX (V.inter α)))
            (deRhamComplexMap (secPullback hωs (opensInter_le_preimage V V ω id hω α))) 1 (Int.ofNat p) := by
      intro q α p η
      refine (mem_eigenSubmodule_iff _ _ 1 (Int.ofNat p) _).mpr ?_
      change deRhamMap (secPullback hωs _) p (deRhamMap (secPullback hπs _) p η) =
        (1 : K) • deRhamMap (secPullback hπs _) p η
      rw [one_smul, ← LinearMap.comp_apply, ← deRhamMap_comp, secPullback_comp]
      have hcongr : ∀ {f g : X ⟶ Y} (hfg : f = g) (hsf : f ≫ sY = sX) (hsg : g ≫ sY = sX)
          (hle_f : V.inter α ≤ f ⁻¹ᵁ U.inter (ρ ∘ α)) (hle_g : V.inter α ≤ g ⁻¹ᵁ U.inter (ρ ∘ α)),
          secPullback hsf hle_f = secPullback hsg hle_g := by
        intro f g hfg; subst hfg; intro _ _ _ _; rfl
      rw [hcongr hωπ _ _ _ _]
    constructor
    · intro x y hxy
      let x' : (cechDeRhamBicomplex sY U).totObj m := x
      let y' : (cechDeRhamBicomplex sY U).totObj m := y
      change x' = y'
      have hpoint : ∀ (p q : ℕ) (h : PLift (p + q = m)) (α : Fin (q + 1) → Fin V.m),
          x' p q h (ρ ∘ α) = y' p q h (ρ ∘ α) := fun p q h α => by
        apply (hloc q α p (hmem_loc q α p)).1
        apply Subtype.ext
        have hxy' : (((pullbackChainMap hπs V U ρ hπ).f (Int.ofNat m) x :
              (cechDeRhamBicomplex sX V).totObj m)) =
            ((pullbackChainMap hπs V U ρ hπ).f (Int.ofNat m) y :
              (cechDeRhamBicomplex sX V).totObj m) := congrArg Subtype.val hxy
        exact congrFun (congrFun (congrFun (congrFun hxy' p) q) h) α
      funext p q h β
      have haux : ∀ (β' : Fin (q + 1) → Fin U.m) (hβ : β' = β),
          x' p q h β' = y' p q h β' → x' p q h β = y' p q h β := by
        intro β' hβ; subst hβ; exact id
      exact haux (ρ ∘ (ρInv ∘ β)) (funext fun k => hright (β k)) (hpoint p q h (ρInv ∘ β))
    · rintro ⟨c, hc⟩
      let c' : (cechDeRhamBicomplex sX V).totObj m := c
      have hc1 : (((pullbackChainMap hωs V V id hω).f (Int.ofNat m) c :
            (cechDeRhamBicomplex sX V).totObj m)) = c' := by
        have h0 := (mem_eigenSubmodule_iff _ (pullbackChainMap hωs V V id hω) 1 (Int.ofNat m) c).mp hc
        simpa using h0
      have hpre : ∀ (p q : ℕ) (h : PLift (p + q = m)) (α : Fin (q + 1) → Fin V.m),
          ∃ η : deRhamSec sY (U.inter (ρ ∘ α)) p,
            deRhamMap (secPullback hπs (opensInter_le_preimage V U π ρ hπ α)) p η = c' p q h α := by
        intro p q h α
        have hceig : (c' p q h α : (deRhamComplex K (Sec sX (V.inter α))).obj (Int.ofNat p)) ∈
            eigenSubmodule (deRhamComplex K (Sec sX (V.inter α)))
              (deRhamComplexMap (secPullback hωs (opensInter_le_preimage V V ω id hω α))) 1 (Int.ofNat p) := by
          refine (mem_eigenSubmodule_iff _ _ 1 (Int.ofNat p) _).mpr ?_
          change deRhamMap (secPullback hωs _) p (c' p q h α) = (1 : K) • c' p q h α
          rw [one_smul]
          exact congrFun (congrFun (congrFun (congrFun hc1 p) q) h) α
        obtain ⟨η, hη⟩ := (hloc q α p (hmem_loc q α p)).2 ⟨c' p q h α, hceig⟩
        exact ⟨η, congrArg Subtype.val hη⟩
      let x : (cechDeRhamBicomplex sY U).totObj m := fun p q h β =>
        deRhamSecRes sY (le_of_eq (congrArg U.inter (funext fun k => (hright (β k)).symm))) p
          (hpre p q h (ρInv ∘ β)).choose
      refine ⟨x, Subtype.ext ?_⟩
      change (fun p q h α => deRhamMap (secPullback hπs (opensInter_le_preimage V U π ρ hπ α)) p
        (x p q h (ρ ∘ α))) = c'
      funext p q h α
      dsimp only [x]
      have hres_eq : ∀ (α₁ α₂ : Fin (q + 1) → Fin V.m) (hα : α₁ = α₂)
          (hle : U.inter (ρ ∘ α₂) ≤ U.inter (ρ ∘ α₁)),
          deRhamSecRes sY hle p (hpre p q h α₁).choose = (hpre p q h α₂).choose := by
        intro α₁ α₂ hα; subst hα; intro hle; exact LinearMap.congr_fun (deRhamSecRes_id sY _ p) _
      rw [hres_eq (ρInv ∘ (ρ ∘ α)) α (funext fun k => hleft (α k)) _]
      exact (hpre p q h α).choose_spec

omit [CharZero K] in
private lemma reynoldsProj_one_mapH {C : KComplex.{u, u} K} (ω : KChainMap C C)
    (n : ℤ) (y : C.H n) :
    (reynoldsProj ω 1).mapH n y = (3 : K)⁻¹ • (y + ω.mapH n y + ω.mapH n (ω.mapH n y)) := by
  obtain ⟨⟨c, hc⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ y
  have h1 : ω.f n c ∈ C.cycles n := by
    rw [KComplex.cycles, LinearMap.mem_ker, ← LinearMap.comp_apply, ω.comm n,
        LinearMap.comp_apply, LinearMap.mem_ker.mp hc, map_zero]
  have h2 : ω.f n (ω.f n c) ∈ C.cycles n := by
    rw [KComplex.cycles, LinearMap.mem_ker, ← LinearMap.comp_apply, ω.comm n,
        LinearMap.comp_apply, LinearMap.mem_ker.mp h1, map_zero]
  have hcyc : (3 : K)⁻¹ • (c + (1 : K) ^ 2 • ω.f n c + (1 : K) • ω.f n (ω.f n c)) ∈ C.cycles n :=
    Submodule.smul_mem _ _ (Submodule.add_mem _ (Submodule.add_mem _ hc (Submodule.smul_mem _ _ h1))
      (Submodule.smul_mem _ _ h2))
  have hm1 : ω.mapH n (Submodule.Quotient.mk ⟨c, hc⟩) = Submodule.Quotient.mk ⟨ω.f n c, h1⟩ := rfl
  have hm2 : ω.mapH n (ω.mapH n (Submodule.Quotient.mk ⟨c, hc⟩)) = Submodule.Quotient.mk ⟨ω.f n (ω.f n c), h2⟩ := rfl
  change Submodule.Quotient.mk (⟨(3 : K)⁻¹ • (c + (1 : K) ^ 2 • ω.f n c + (1 : K) • ω.f n (ω.f n c)), hcyc⟩ : C.cycles n) = _
  rw [hm2, hm1, ← Submodule.Quotient.mk_add, ← Submodule.Quotient.mk_add, ← Submodule.Quotient.mk_smul]
  exact congrArg (Submodule.Quotient.mk (p := _)) (Subtype.ext (by
    change (3 : K)⁻¹ • (c + (1 : K) ^ 2 • ω.f n c + (1 : K) • ω.f n (ω.f n c)) =
      (3 : K)⁻¹ • (c + ω.f n c + ω.f n (ω.f n c))
    simp only [one_pow, one_smul]))

omit [CharZero K] in
private lemma H_dR_pullback_eq_of_hom {X Y : Scheme.{u}} [X.IsSeparated] [Y.IsSeparated]
    {sX : X ⟶ Spec (CommRingCat.of K)} {sY : Y ⟶ Spec (CommRingCat.of K)}
    {f g : X ⟶ Y} (hfg : f = g) (hsf : f ≫ sY = sX) (hsg : g ≫ sY = sX)
    (hX : Nonempty (FinAffineCover X)) (hY : Nonempty (FinAffineCover Y)) (n : ℤ) :
    H_dR_pullback hsf hX hY n = H_dR_pullback hsg hX hY n := by
  subst hfg; rfl

private lemma abs_exists_trPi {X Y : Scheme.{u}} [X.IsSeparated] [Y.IsSeparated]
    {sX : X ⟶ Spec (CommRingCat.of K)} {sY : Y ⟶ Spec (CommRingCat.of K)}
    (hX : Nonempty (FinAffineCover X)) (hY : Nonempty (FinAffineCover Y))
    (U : FinAffineCover Y) (V : FinAffineCover X)
    (ρ : Fin V.m → Fin U.m) (ρInv : Fin U.m → Fin V.m)
    (hleft : ∀ i, ρInv (ρ i) = i) (hright : ∀ j, ρ (ρInv j) = j)
    {π : X ⟶ Y} {ω : X ⟶ X}
    (hπs : π ≫ sY = sX) (hωs : ω ≫ sX = sX)
    (hω3 : ω ≫ ω ≫ ω = 𝟙 X) (hωπ : ω ≫ π = π)
    (hVπ : ∀ i : Fin V.m, V.open_ i ≤ π ⁻¹ᵁ U.open_ (ρ i))
    (hVω : ∀ i : Fin V.m, V.open_ i ≤ ω ⁻¹ᵁ V.open_ i)
    (hloc : ∀ (q : ℕ) (α : Fin (q + 1) → Fin V.m) (p : ℕ),
      let π_α := secPullback hπs (opensInter_le_preimage V U π ρ hVπ α)
      let ω_α := secPullback hωs (opensInter_le_preimage V V ω id hVω α)
      ∀ hmem : ∀ η : deRhamSec sY (U.inter (ρ ∘ α)) p,
          deRhamMap π_α p η ∈ eigenSubmodule (deRhamComplex K (Sec sX (V.inter α)))
            (deRhamComplexMap ω_α) 1 (Int.ofNat p),
        Function.Bijective (fun η : deRhamSec sY (U.inter (ρ ∘ α)) p =>
          (⟨deRhamMap π_α p η, hmem η⟩ :
            eigenSubmodule (deRhamComplex K (Sec sX (V.inter α)))
              (deRhamComplexMap ω_α) 1 (Int.ofNat p)))) :
    ∃ tr : ∀ n : ℤ, H_dR sX hX n →ₗ[K] H_dR sY hY n,
      (∀ n : ℤ, (tr n).comp (H_dR_pullback hπs hX hY n) = LinearMap.id) ∧
      (∀ (n : ℤ) (x : H_dR sX hX n), tr n (H_dR_pullback hωs hX hX n x) = tr n x) ∧
      (∀ {σX : X ⟶ X} {σY : Y ⟶ Y} (hσXs : σX ≫ sX = sX) (hσYs : σY ≫ sY = sY),
        ω ≫ σX = σX ≫ ω → σX ≫ π = π ≫ σY →
        ∀ (n : ℤ) (x : H_dR sX hX n),
          tr n (H_dR_pullback hσXs hX hX n x) = H_dR_pullback hσYs hY hY n (tr n x)) := by
  let piMap : KChainMap (cechDeRhamComplex sY U) (cechDeRhamComplex sX V) :=
    pullbackChainMap hπs V U ρ hVπ
  let omMap : KChainMap (cechDeRhamComplex sX V) (cechDeRhamComplex sX V) :=
    pullbackChainMap hωs V V id hVω
  have hcomp_eq : omMap.comp piMap = piMap :=
    pullbackChainMap_comp_eq_of_hom hπs hωs hωπ U V ρ hVπ hVω
  have hom3 : omMap.comp (omMap.comp omMap) = KChainMap.id (cechDeRhamComplex sX V) :=
    pullbackChainMap_pow_three_eq_id hωs hω3 V hVω
  let piEig : KChainMap (cechDeRhamComplex sY U) (eigenComplex (cechDeRhamComplex sX V) omMap 1) :=
    { f := fun n =>
        { toFun := fun c =>
            ⟨piMap.f n c,
              (mem_eigenSubmodule_iff _ omMap 1 n (piMap.f n c)).mpr (by
                rw [one_smul]
                exact LinearMap.congr_fun (congrArg (fun φ => φ.f n) hcomp_eq) c)⟩
          map_add' := fun _ _ => Subtype.ext (map_add _ _ _)
          map_smul' := fun _ _ => Subtype.ext (map_smul _ _ _) }
      comm := fun n => LinearMap.ext fun c => Subtype.ext (LinearMap.congr_fun (piMap.comm n) c) }
  have hbij : ∀ n : ℤ, Function.Bijective (piEig.f n) := fun n =>
    pullbackChainMap_eigen1_bijective hπs hωs hωπ U V ρ ρInv hleft hright hVπ hVω hcomp_eq hloc n
  let eEig := fun n => LinearEquiv.ofBijective (piEig.f n) (hbij n)
  let piInv : KChainMap (eigenComplex (cechDeRhamComplex sX V) omMap 1) (cechDeRhamComplex sY U) :=
    { f := fun n => (eEig n).symm.toLinearMap
      comm := fun n => LinearMap.ext fun y => by
         apply (hbij (n + 1)).1
         simp only [LinearMap.comp_apply, LinearEquiv.coe_coe]
         have h1 := LinearMap.congr_fun (piEig.comm n) ((eEig n).symm y)
         simp only [LinearMap.comp_apply] at h1
         have h2 : piEig.f n ((eEig n).symm y) = y := (eEig n).apply_symm_apply y
         have h3 : piEig.f (n + 1) ((eEig (n + 1)).symm ((eigenComplex (cechDeRhamComplex sX V) omMap 1).d n y)) =
             (eigenComplex (cechDeRhamComplex sX V) omMap 1).d n y :=
           (eEig (n + 1)).apply_symm_apply _
         rw [← h1, h2, h3] }
  let trChain : KChainMap (cechDeRhamComplex sX V) (cechDeRhamComplex sY U) :=
    piInv.comp (reynoldsToEigen omMap hom3 1 (one_pow 3))
  let tr : ∀ n : ℤ, H_dR sX hX n →ₗ[K] H_dR sY hY n := fun n =>
    (H_dR_equiv sY hY U n).toLinearMap ∘ₗ trChain.mapH n ∘ₗ (H_dR_equiv sX hX V n).symm.toLinearMap
  have htr_pb : ∀ n : ℤ, (tr n).comp (H_dR_pullback hπs hX hY n) = LinearMap.id := by
    have hchain : trChain.comp piMap = KChainMap.id (cechDeRhamComplex sY U) := by
      apply KChainMap.ext; intro k; apply LinearMap.ext; intro c
      change (eEig k).symm ((reynoldsToEigen omMap hom3 1 (one_pow 3)).f k (piMap.f k c)) = c
      apply (eEig k).injective; rw [LinearEquiv.apply_symm_apply]; apply Subtype.ext
      have h1 : omMap.f k (piMap.f k c) = piMap.f k c :=
        LinearMap.congr_fun (congrArg (fun φ => φ.f k) hcomp_eq) c
      change (3 : K)⁻¹ • (piMap.f k c + (1 : K) ^ 2 • omMap.f k (piMap.f k c) +
          (1 : K) • omMap.f k (omMap.f k (piMap.f k c))) = piMap.f k c
      rw [h1, h1, one_pow, one_smul]
      have h3 : (3 : K) ≠ 0 := by norm_num
      have hsum : ∀ v : (cechDeRhamComplex sX V).obj k, v + v + v = (3 : K) • v := fun v => by
        rw [show (3 : K) = 1 + 1 + 1 by norm_num, add_smul, add_smul, one_smul]
      rw [hsum, smul_smul, inv_mul_cancel₀ h3, one_smul]
    intro n
    rw [H_dR_pullback_eq_pullbackChainMap hπs hX hY V U ρ hVπ n]
    ext x
    simp only [tr, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearMap.id_apply, LinearEquiv.symm_apply_apply]
    have h := LinearMap.congr_fun (congrArg (fun φ => φ.mapH n) hchain) ((H_dR_equiv sY hY U n).symm x)
    rw [KChainMap.mapH_comp, KChainMap.mapH_id] at h
    simp only [LinearMap.comp_apply, LinearMap.id_apply] at h
    change H_dR_equiv sY hY U n (trChain.mapH n (piMap.mapH n _)) = x
    rw [h, LinearEquiv.apply_symm_apply]
  have hpb_tr : ∀ (n : ℤ) (x : H_dR sX hX n),
      let ωH := H_dR_pullback hωs hX hX n
      H_dR_pullback hπs hX hY n (tr n x) = (3 : K)⁻¹ • (x + ωH x + ωH (ωH x)) := by
    have hchain : piMap.comp trChain = reynoldsProj omMap 1 := by
      apply KChainMap.ext; intro k; apply LinearMap.ext; intro c
      change (eEig k ((eEig k).symm ((reynoldsToEigen omMap hom3 1 (one_pow 3)).f k c))).1 = _
      rw [LinearEquiv.apply_symm_apply]; rfl
    intro n x ωH
    rw [H_dR_pullback_eq_pullbackChainMap hπs hX hY V U ρ hVπ n]
    simp only [tr, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply]
    have h := LinearMap.congr_fun (congrArg (fun φ => φ.mapH n) hchain) ((H_dR_equiv sX hX V n).symm x)
    rw [KChainMap.mapH_comp] at h
    simp only [LinearMap.comp_apply] at h
    change H_dR_equiv sX hX V n (piMap.mapH n (trChain.mapH n _)) = _
    rw [h]
    set e := H_dR_equiv sX hX V n
    have hωH : ωH = e.toLinearMap ∘ₗ omMap.mapH n ∘ₗ e.symm.toLinearMap :=
      H_dR_pullback_eq_pullbackChainMap hωs hX hX V V id hVω n
    rw [reynoldsProj_one_mapH omMap n (e.symm x), map_smul, map_add, map_add, e.apply_symm_apply]
    simp only [hωH, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply]
  have hinj : ∀ n : ℤ, Function.Injective (H_dR_pullback hπs hX hY n) := fun n a b hab => by
    have h := congrArg (tr n) hab
    have ha := LinearMap.congr_fun (htr_pb n) a
    have hb := LinearMap.congr_fun (htr_pb n) b
    simpa [LinearMap.comp_apply] using ha.symm.trans (h.trans hb)
  refine ⟨tr, htr_pb, ?_, ?_⟩
  · intro n x
    apply hinj n
    rw [hpb_tr n, hpb_tr n]
    let ωH := H_dR_pullback hωs hX hX n
    have hωH3 : ωH (ωH (ωH x)) = x := by
      have h1 := LinearMap.congr_fun (H_dR_pullback_comp hωs hωs hX hX hX n) x
      have h2 := LinearMap.congr_fun (H_dR_pullback_comp hωs
        (by rw [Category.assoc, hωs, hωs] : (ω ≫ ω) ≫ sX = sX) hX hX hX n) x
      have h3 : H_dR_pullback (f := ω ≫ ω ≫ ω)
          (by rw [Category.assoc, Category.assoc, hωs, hωs, hωs]) hX hX n x = x := by
        rw [H_dR_pullback_eq_of_hom hω3 _ (Category.id_comp sX) hX hX n,
            H_dR_pullback_id, LinearMap.id_apply]
      change ωH (ωH (ωH x)) = x
      rw [show ωH (ωH x) = H_dR_pullback (f := ω ≫ ω) (by rw [Category.assoc, hωs, hωs]) hX hX n x from h1.symm]
      exact h2.symm.trans h3
    change (3 : K)⁻¹ • (ωH x + ωH (ωH x) + ωH (ωH (ωH x))) = (3 : K)⁻¹ • (x + ωH x + ωH (ωH x))
    rw [hωH3]; congr 1; abel
  · intro σX σY hσXs hσYs hωσ hσπ n x
    apply hinj n
    let ωH := H_dR_pullback hωs hX hX n
    let σXH := H_dR_pullback hσXs hX hX n
    let σYH := H_dR_pullback hσYs hY hY n
    let πH := H_dR_pullback hπs hX hY n
    have hωσH : ∀ z, ωH (σXH z) = σXH (ωH z) := fun z => by
      have h1 := LinearMap.congr_fun (H_dR_pullback_comp hωs hσXs hX hX hX n) z
      have h2 := LinearMap.congr_fun (H_dR_pullback_comp hσXs hωs hX hX hX n) z
      exact h1.symm.trans ((LinearMap.congr_fun (H_dR_pullback_eq_of_hom hωσ _ _ hX hX n) z).trans h2)
    have hπσH : ∀ y, πH (σYH y) = σXH (πH y) := fun y => by
      have h1 := LinearMap.congr_fun (H_dR_pullback_comp hπs hσYs hX hY hY n) y
      have h2 := LinearMap.congr_fun (H_dR_pullback_comp hσXs hπs hX hX hY n) y
      exact h1.symm.trans ((LinearMap.congr_fun (H_dR_pullback_eq_of_hom hσπ.symm _ _ hX hY n) y).trans h2)
    change πH (tr n (σXH x)) = πH (σYH (tr n x))
    rw [hπσH, hpb_tr n, hpb_tr n, map_smul, map_add, map_add]
    change (3 : K)⁻¹ • (σXH x + ωH (σXH x) + ωH (ωH (σXH x))) =
      (3 : K)⁻¹ • (σXH x + σXH (ωH x) + σXH (ωH (ωH x)))
    rw [hωσH x, hωσH (ωH x)]

variable {H : MvPolynomial (Fin 4) K}
variable (hS : SmoothSextic K H) (ζ : K) (hζ : ζ ^ 2 + ζ + 1 = 0)

private lemma piW16_local_eigen1_bijective {q : ℕ} (α : Fin (q + 1) → Fin 16) (p : ℕ) :
    let π_α := secPullback (piTK_comp_sP3 K H hS.isHomog)
      (opensInter_le_preimage (smoothCover16T hS) (smoothCover16 hS) (piTK K H hS.isHomog) id
        (smoothCover16T_le_pi_preimage hS) α)
    let ω_α := secPullback (omegaTK_comp_sT K H hS.isHomog ζ hζ)
      (opensInter_le_preimage (smoothCover16T hS) (smoothCover16T hS) (omegaTK K H hS.isHomog ζ hζ) id
        (smoothCover16T_le_omega_preimage hS ζ hζ) α)
    ∀ hmem : ∀ η : deRhamSec (sP3 K) ((smoothCover16 hS).inter (id ∘ α)) p,
        deRhamMap π_α p η ∈ eigenSubmodule (deRhamComplex K (Sec (sT K H hS.isHomog) ((smoothCover16T hS).inter α)))
          (deRhamComplexMap ω_α) 1 (Int.ofNat p),
      Function.Bijective (fun η : deRhamSec (sP3 K) ((smoothCover16 hS).inter (id ∘ α)) p =>
        (⟨deRhamMap π_α p η, hmem η⟩ :
          eigenSubmodule (deRhamComplex K (Sec (sT K H hS.isHomog) ((smoothCover16T hS).inter α)))
            (deRhamComplexMap ω_α) 1 (Int.ofNat p))) := by
  intro π_α ω_α hmem
  by_cases heq : (w16Pair (α 0)).1 = (w16Pair (α 0)).2
  · exact deRham_eigen1_bijective_of_equiv ζ hζ p
      (etale_tr_equiv (isUnit_hInAway_of_eq hS α heq) ζ hζ p)
      (etale_tr_equiv_val ζ hζ (isUnit_hInAway_of_eq hS α heq) p)
      (w16BaseSecEquiv hS α) (w16CovSecEquiv hS α) π_α ω_α
      (AlgHom.ext fun a => w16CovSecEquiv_ofBase hS α a)
      (AlgHom.ext fun x => w16CovSecEquiv_deckAut hS ζ hζ α x)
      hmem
  · exact deRham_eigen1_bijective_of_equiv ζ hζ p
      (smooth_tr_equiv (smoothChartData_w16 hS α heq) ζ hζ p)
      (smooth_tr_equiv_val ζ hζ (smoothChartData_w16 hS α heq) p)
      (w16BaseSecEquiv hS α) (w16CovSecEquiv hS α) π_α ω_α
      (AlgHom.ext fun a => w16CovSecEquiv_ofBase hS α a)
      (AlgHom.ext fun x => w16CovSecEquiv_deckAut hS ζ hζ α x)
      hmem

lemma exists_trPi : ∃ f, IsTrPiFamily hS ζ hζ f := by
  obtain ⟨tr, h1, h2, h3⟩ := abs_exists_trPi
    ⟨tkStdCover K H hS.isHomog⟩ ⟨p3StdCover K⟩ (smoothCover16 hS) (smoothCover16T hS)
    id id (fun _ => rfl) (fun _ => rfl)
    (piTK_comp_sP3 K H hS.isHomog) (omegaTK_comp_sT K H hS.isHomog ζ hζ)
    (omegaTK_pow_three K H hS.isHomog ζ hζ) (omegaTK_comp_piTK K H hS.isHomog ζ hζ)
    (smoothCover16T_le_pi_preimage hS) (smoothCover16T_le_omega_preimage hS ζ hζ)
    (fun _ α p => piW16_local_eigen1_bijective hS ζ hζ α p)
  exact ⟨tr, h1, h2, fun hσH n x => h3
    (sigmaTK_comp_sT K H hS.isHomog hσH) (sigmaP3_comp_sP3 K)
    (omegaTK_comm_sigmaTK K H hS.isHomog ζ hζ hσH) (sigmaTK_comp_piTK K H hS.isHomog hσH) n x⟩

end GlobalTraceProof

end FptCyclicHomotopy

end

universe u

theorem solution : FptCyclicHomotopy.CyclicGlobalTraceProp.{u} where
  exists_trPi := @FptCyclicHomotopy.exists_trPi.{u}
