-- Prove2me | solution 1 for HodgeComputer.FourPlusTwoResidual.Proof.purityAffine3_localEngine2
-- status  : ACCEPTED   (prove)
-- author  : @benediamond
-- created : 2026-12-02T18:34:42.370172+00:00
-- url     : https://prove2.me/submissions/d204bd05-429d-4957-b9c7-314877887b47

import Definitions.hex_6c.hex_e8.Def_HodgeComputerFPT_PurityAffine3_Core
import Theorems.hex_ba.hex_52.Thm_HodgeComputer_FourPlusTwoResidual_Proof_purityAffine3_localEngine1

set_option autoImplicit false

noncomputable section

open CategoryTheory AlgebraicGeometry Opposite TopologicalSpace Limits
open scoped BigOperators Polynomial

namespace FptCech

open HodgeComputer.CechDeRham

universe u

section LocalEngine2Proof

variable {K : Type u} [CommRing K]

private lemma SupportVanishesLocally.mono {X : Scheme.{u}} [X.IsSeparated]
    {sX : X ⟶ Spec (CommRingCat.of K)} {W : X.Opens} {N₁ N₂ : ℤ}
    (hN : N₁ ≤ N₂) (h : SupportVanishesLocally sX W N₂) :
    SupportVanishesLocally sX W N₁ :=
  (HodgeComputer.FourPlusTwoResidual.Proof.purityAffine3_localEngine1.{u}).SupportVanishesLocally_mono hN h

private lemma SupportVanishesLocally.congr {X : Scheme.{u}} [X.IsSeparated]
    {sX : X ⟶ Spec (CommRingCat.of K)} {W₁ W₂ : X.Opens} {N : ℤ}
    (hW : W₁ = W₂) (h : SupportVanishesLocally sX W₁ N) :
    SupportVanishesLocally sX W₂ N :=
  (HodgeComputer.FourPlusTwoResidual.Proof.purityAffine3_localEngine1.{u}).SupportVanishesLocally_congr hW h

private lemma SupportVanishesLocally.top {X : Scheme.{u}} [X.IsSeparated]
    (sX : X ⟶ Spec (CommRingCat.of K)) (N : ℤ) :
    SupportVanishesLocally sX ⊤ N :=
  (HodgeComputer.FourPlusTwoResidual.Proof.purityAffine3_localEngine1.{u}).SupportVanishesLocally_top sX N

private theorem SupportVanishesLocally.of_iso {X₁ X₂ : Scheme.{u}} [X₁.IsSeparated] [X₂.IsSeparated]
    {sX₁ : X₁ ⟶ Spec (CommRingCat.of K)} {sX₂ : X₂ ⟶ Spec (CommRingCat.of K)}
    (e : X₁ ≅ X₂) (he : e.hom ≫ sX₂ = sX₁) {W₂ : X₂.Opens} {N : ℤ}
    (h : SupportVanishesLocally sX₂ W₂ N) :
    SupportVanishesLocally sX₁ (e.hom ⁻¹ᵁ W₂) N :=
  (HodgeComputer.FourPlusTwoResidual.Proof.purityAffine3_localEngine1.{u}).SupportVanishesLocally_of_iso e he h

private theorem SupportVanishesLocally.of_affine_cover {X : Scheme.{u}} [X.IsSeparated]
    {sX : X ⟶ Spec (CommRingCat.of K)} {W : X.Opens} {m : ℕ} (V : Fin m → X.Opens)
    (hVaff : ∀ i, IsAffineOpen (V i)) (hcov : W ⊔ ⨆ i, V i = ⊤) {N : ℤ}
    (hloc : ∀ i, SupportVanishesLocally ((V i).ι ≫ sX) ((V i).ι ⁻¹ᵁ W) N) :
    SupportVanishesLocally sX W N :=
  (HodgeComputer.FourPlusTwoResidual.Proof.purityAffine3_localEngine1.{u}).SupportVanishesLocally_of_affine_cover V hVaff hcov hloc

private theorem SupportVanishesLocally.of_strat {X : Scheme.{u}} [X.IsSeparated]
    {sX : X ⟶ Spec (CommRingCat.of K)} {W U : X.Opens} (hWU : W ≤ U)
    (hUcov : Nonempty (FinAffineCover U.toScheme)) {N : ℤ}
    (hXU : SupportVanishesLocally sX U N)
    (hUW : SupportVanishesLocally (U.ι ≫ sX) (U.ι ⁻¹ᵁ W) N) :
    SupportVanishesLocally sX W N :=
  (HodgeComputer.FourPlusTwoResidual.Proof.purityAffine3_localEngine1.{u}).SupportVanishesLocally_of_strat hWU hUcov hXU hUW

private def openPreimageIso {X : Scheme.{u}} {W V : X.Opens} (hWV : W ≤ V) :
    (V.ι ⁻¹ᵁ W).toScheme ≅ W.toScheme :=
  IsOpenImmersion.isoOfRangeEq ((V.ι ⁻¹ᵁ W).ι ≫ V.ι) W.ι (by
    have hr : ((V.ι ⁻¹ᵁ W).ι ≫ V.ι).opensRange = W.ι.opensRange := by
      rw [Scheme.Hom.opensRange_comp, Scheme.Opens.opensRange_ι,
        Scheme.Hom.image_preimage_eq_opensRange_inf, Scheme.Opens.opensRange_ι,
        Scheme.Opens.opensRange_ι, inf_eq_right.mpr hWV]
    exact (Scheme.Hom.coe_opensRange _).symm.trans
      ((congrArg (fun S : X.Opens => (S : Set X)) hr).trans (Scheme.Hom.coe_opensRange _)))

@[reassoc]
private lemma openPreimageIso_hom_fac {X : Scheme.{u}} {W V : X.Opens} (hWV : W ≤ V) :
    (openPreimageIso hWV).hom ≫ W.ι = (V.ι ⁻¹ᵁ W).ι ≫ V.ι :=
  IsOpenImmersion.isoOfRangeEq_hom_fac _ _ _

lemma SpecSupportVanishes.mono {R : Type u} [CommRing R] [Algebra K R]
    {m : ℕ} {fs : Fin m → R} {N₁ N₂ : ℤ} (hN : N₁ ≤ N₂)
    (h : SpecSupportVanishes K R fs N₂) : SpecSupportVanishes K R fs N₁ :=
  SupportVanishesLocally.mono hN h

private lemma mem_specOpen_iff {R : Type u} [CommRing R] {m : ℕ} (fs : Fin m → R)
    (p : PrimeSpectrum R) :
    p ∈ (specOpen fs : Opens (PrimeSpectrum R)) ↔ ∃ i : Fin m, fs i ∉ p.asIdeal := by
  change p ∈ ⨆ i : Fin m, PrimeSpectrum.basicOpen (fs i) ↔ _
  rw [Opens.mem_iSup]
  rfl

/-- Zero-locus / radical invariance of `SpecSupportVanishes`. -/
lemma SpecSupportVanishes.of_zeroLocus_eq {R : Type u} [CommRing R] [Algebra K R]
    {m₁ m₂ : ℕ} {fs : Fin m₁ → R} {gs : Fin m₂ → R} {N : ℤ}
    (heq : ∀ p : PrimeSpectrum R, (∀ i, fs i ∈ p.asIdeal) ↔ (∀ j, gs j ∈ p.asIdeal))
    (h : SpecSupportVanishes K R fs N) : SpecSupportVanishes K R gs N := by
  have hop : specOpen fs = specOpen gs := by
    apply Opens.ext; ext (p : PrimeSpectrum R)
    change p ∈ (specOpen fs : Opens (PrimeSpectrum R)) ↔ p ∈ (specOpen gs : Opens (PrimeSpectrum R))
    rw [mem_specOpen_iff, mem_specOpen_iff, ← not_iff_not]
    push Not
    exact heq p
  exact SupportVanishesLocally.congr hop h

/-- Empty zero locus (`1 ∈ Ideal.span (Set.range fs)`): vanishes in all degrees. -/
lemma SpecSupportVanishes.of_one_mem {R : Type u} [CommRing R] [Algebra K R]
    {m : ℕ} {fs : Fin m → R} {N : ℤ}
    (h1 : (1 : R) ∈ Ideal.span (Set.range fs)) : SpecSupportVanishes K R fs N := by
  have htop : specOpen fs = ⊤ := by
    apply Opens.ext; ext (p : PrimeSpectrum R)
    refine ⟨fun _ => trivial, fun _ => ?_⟩
    change p ∈ (specOpen fs : Opens (PrimeSpectrum R))
    rw [mem_specOpen_iff]
    by_contra hnot
    push Not at hnot
    have hle : Ideal.span (Set.range fs) ≤ p.asIdeal := by
      rw [Ideal.span_le]
      rintro _ ⟨i, rfl⟩
      exact hnot i
    exact p.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem p.asIdeal (hle h1) isUnit_one)
  exact SupportVanishesLocally.congr htop.symm (SupportVanishesLocally.top (specHom K R) N)

/-- Invariance of `SpecSupportVanishes` under `K`-algebra isomorphisms. -/
theorem SpecSupportVanishes.algEquiv {R₁ R₂ : Type u} [CommRing R₁] [CommRing R₂]
    [Algebra K R₁] [Algebra K R₂] (e : R₁ ≃ₐ[K] R₂) {m : ℕ} {fs : Fin m → R₁} {N : ℤ}
    (h : SpecSupportVanishes K R₁ fs N) :
    SpecSupportVanishes K R₂ (e ∘ fs) N := by
  let iso : Spec (CommRingCat.of R₂) ≅ Spec (CommRingCat.of R₁) :=
    { hom := Spec.map (CommRingCat.ofHom e.toRingHom)
      inv := Spec.map (CommRingCat.ofHom e.symm.toRingHom)
      hom_inv_id := by
        rw [← Spec.map_comp]
        have h1 : CommRingCat.ofHom e.symm.toRingHom ≫ CommRingCat.ofHom e.toRingHom = 𝟙 _ := by
          ext x; exact e.apply_symm_apply x
        rw [h1, Spec.map_id]
      inv_hom_id := by
        rw [← Spec.map_comp]
        have h1 : CommRingCat.ofHom e.toRingHom ≫ CommRingCat.ofHom e.symm.toRingHom = 𝟙 _ := by
          ext x; exact e.symm_apply_apply x
        rw [h1, Spec.map_id] }
  have he : iso.hom ≫ specHom K R₁ = specHom K R₂ := by
    change Spec.map (CommRingCat.ofHom e.toRingHom) ≫ Spec.map (CommRingCat.ofHom (algebraMap K R₁)) =
      Spec.map (CommRingCat.ofHom (algebraMap K R₂))
    rw [← Spec.map_comp]
    congr 1
    ext k
    exact e.commutes k
  have hpre : iso.hom ⁻¹ᵁ specOpen fs = specOpen (e ∘ fs) := by
    apply Opens.ext; ext (p : PrimeSpectrum R₂)
    change PrimeSpectrum.comap e.toRingHom p ∈ (specOpen fs : Opens (PrimeSpectrum R₁)) ↔
      p ∈ (specOpen (e ∘ fs) : Opens (PrimeSpectrum R₂))
    rw [mem_specOpen_iff, mem_specOpen_iff]
    rfl
  exact SupportVanishesLocally.congr hpre (SupportVanishesLocally.of_iso iso he h)

/-- Principal open cover rule on `Spec R`: if `1 ∈ (fs) + (a_0, …, a_{k-1})` and
`SpecSupportVanishes` holds on every `Localization.Away (a j)`, then it holds on `R`. -/
theorem SpecSupportVanishes.of_cover {R : Type u} [CommRing R] [Algebra K R]
    {m k : ℕ} {fs : Fin m → R} (a : Fin k → R) {N : ℤ}
    (hcov : (1 : R) ∈ Ideal.span (Set.range fs) ⊔ Ideal.span (Set.range a))
    (hloc : ∀ j : Fin k,
      SpecSupportVanishes K (Localization.Away (a j))
        (algebraMap R (Localization.Away (a j)) ∘ fs) N) :
    SpecSupportVanishes K R fs N := by
  let V : Fin k → (Spec (CommRingCat.of R)).Opens := fun j => PrimeSpectrum.basicOpen (a j)
  have hVaff : ∀ j, IsAffineOpen (V j) := fun j =>
    IsAffineOpen.Spec_basicOpen (R := CommRingCat.of R) (a j)
  have hVcov : specOpen fs ⊔ ⨆ j, V j = ⊤ := by
    apply Opens.ext; ext (p : PrimeSpectrum R)
    refine ⟨fun _ => trivial, fun _ => ?_⟩
    by_contra hnot
    change ¬(p ∈ (specOpen fs : Opens (PrimeSpectrum R)) ∨
      p ∈ (specOpen a : Opens (PrimeSpectrum R))) at hnot
    push Not at hnot
    obtain ⟨h1, h2⟩ := hnot
    rw [mem_specOpen_iff] at h1 h2
    push Not at h1 h2
    have hle1 : Ideal.span (Set.range fs) ≤ p.asIdeal := by
      rw [Ideal.span_le]; rintro _ ⟨i, rfl⟩; exact h1 i
    have hle2 : Ideal.span (Set.range a) ≤ p.asIdeal := by
      rw [Ideal.span_le]; rintro _ ⟨j, rfl⟩; exact h2 j
    exact p.isPrime.ne_top
      (Ideal.eq_top_of_isUnit_mem p.asIdeal ((sup_le hle1 hle2) hcov) isUnit_one)
  refine SupportVanishesLocally.of_affine_cover V hVaff hVcov fun j => ?_
  let iso : (V j).toScheme ≅ Spec (CommRingCat.of (Localization.Away (a j))) :=
    AlgebraicGeometry.basicOpenIsoSpecAway (R := CommRingCat.of R) (a j)
  have hiso_s : iso.hom ≫ specHom K (Localization.Away (a j)) = (V j).ι ≫ specHom K R := by
    have h1 : specHom K (Localization.Away (a j)) =
        Spec.map (CommRingCat.ofHom (algebraMap R (Localization.Away (a j)))) ≫ specHom K R := by
      rw [← Spec.map_comp]
      exact congrArg Spec.map (by
        ext c
        exact (IsScalarTower.algebraMap_apply K R (Localization.Away (a j)) c).symm)
    rw [h1, ← Category.assoc, AlgebraicGeometry.basicOpenIsoSpecAway_hom_SpecMap]
  have hpre : iso.hom ⁻¹ᵁ specOpen (algebraMap R (Localization.Away (a j)) ∘ fs) =
      (V j).ι ⁻¹ᵁ specOpen fs := by
    have hcomp : iso.hom ≫ Spec.map (CommRingCat.ofHom (algebraMap R (Localization.Away (a j)))) =
        (V j).ι := AlgebraicGeometry.basicOpenIsoSpecAway_hom_SpecMap (R := CommRingCat.of R) (a j)
    rw [← hcomp, Scheme.Hom.comp_preimage]
    congr 1
    apply Opens.ext; ext (p : PrimeSpectrum (Localization.Away (a j)))
    change p ∈ (specOpen (algebraMap R (Localization.Away (a j)) ∘ fs) :
        Opens (PrimeSpectrum (Localization.Away (a j)))) ↔
      PrimeSpectrum.comap (algebraMap R (Localization.Away (a j))) p ∈
        (specOpen fs : Opens (PrimeSpectrum R))
    rw [mem_specOpen_iff, mem_specOpen_iff]
    rfl
  exact SupportVanishesLocally.congr hpre
    (SupportVanishesLocally.of_iso iso hiso_s (hloc j))

/-- Single-element stratification rule on `Spec R`:
if supported cohomology vanishes along `V(fs, a)` on `Spec R` AND along `V(fs)` on
`Spec (Localization.Away a)`, then it vanishes along `V(fs)` on `Spec R`! -/
theorem SpecSupportVanishes.of_strat {R : Type u} [CommRing R] [Algebra K R]
    {m : ℕ} {fs : Fin m → R} (a : R) {N : ℤ}
    (hclosed : SpecSupportVanishes K R (Fin.snoc (α := fun _ => R) fs a) N)
    (hopen : SpecSupportVanishes K (Localization.Away a)
      (algebraMap R (Localization.Away a) ∘ fs) N) :
    SpecSupportVanishes K R fs N := by
  let fs' : Fin (m + 1) → R := Fin.snoc (α := fun _ => R) fs a
  let W := specOpen fs
  let U := specOpen fs'
  have hWU : W ≤ U := by
    refine iSup_le fun i => ?_
    have hi : PrimeSpectrum.basicOpen (fs i) = PrimeSpectrum.basicOpen (fs' i.castSucc) := by
      dsimp only [fs']; rw [Fin.snoc_castSucc]
    rw [hi]
    exact le_iSup (fun j : Fin (m + 1) => PrimeSpectrum.basicOpen (fs' j)) i.castSucc
  have hUcov : Nonempty (FinAffineCover U.toScheme) := by
    refine ⟨FinAffineCover.ofOpensFamily
      (fun j : Fin (m + 1) => (PrimeSpectrum.basicOpen (fs' j) : (Spec (CommRingCat.of R)).Opens))
      (fun j => le_iSup (fun l => PrimeSpectrum.basicOpen (fs' l)) j)
      (fun j => IsAffineOpen.Spec_basicOpen (R := CommRingCat.of R) (fs' j)) rfl⟩
  refine SupportVanishesLocally.of_strat hWU hUcov hclosed ?_
  let Da : (Spec (CommRingCat.of R)).Opens := PrimeSpectrum.basicOpen a
  have hDa_le : Da ≤ U := by
    have hlast : Da = PrimeSpectrum.basicOpen (fs' (Fin.last m)) := by
      dsimp only [fs', Da]; rw [Fin.snoc_last]
    rw [hlast]
    exact le_iSup (fun l : Fin (m + 1) => PrimeSpectrum.basicOpen (fs' l)) (Fin.last m)
  let V1 : Fin 1 → U.toScheme.Opens := fun _ => U.ι ⁻¹ᵁ Da
  have hV1aff : ∀ i, IsAffineOpen (V1 i) := fun _ => by
    rw [← U.ι.isAffineOpen_iff_of_isOpenImmersion, Scheme.Hom.image_preimage_eq_opensRange_inf,
      Scheme.Opens.opensRange_ι, inf_eq_right.mpr hDa_le]
    exact IsAffineOpen.Spec_basicOpen (R := CommRingCat.of R) a
  have hV1cov : (U.ι ⁻¹ᵁ W) ⊔ ⨆ i : Fin 1, V1 i = ⊤ := by
    apply Opens.ext; ext x
    refine ⟨fun _ => trivial, fun _ => ?_⟩
    let p : PrimeSpectrum R := U.ι x
    have hx : p ∈ (specOpen fs' : Opens (PrimeSpectrum R)) := x.2
    rw [mem_specOpen_iff] at hx
    obtain ⟨j, hj⟩ := hx
    refine Fin.lastCases ?_ (fun i hi => ?_) j hj
    · intro hlast
      dsimp only [fs'] at hlast
      rw [Fin.snoc_last] at hlast
      exact Or.inr (Opens.mem_iSup.mpr ⟨0, hlast⟩)
    · dsimp only [fs'] at hi
      rw [Fin.snoc_castSucc] at hi
      exact Or.inl (show p ∈ (specOpen fs : Opens (PrimeSpectrum R)) from
        (mem_specOpen_iff fs p).mpr ⟨i, hi⟩)
  refine SupportVanishesLocally.of_affine_cover V1 hV1aff hV1cov fun _ => ?_
  let iso : (V1 0).toScheme ≅ Spec (CommRingCat.of (Localization.Away a)) :=
    (openPreimageIso hDa_le).trans
      (AlgebraicGeometry.basicOpenIsoSpecAway (R := CommRingCat.of R) a)
  have hiso_fac : iso.hom ≫ Spec.map (CommRingCat.ofHom (algebraMap R (Localization.Away a))) =
      (V1 0).ι ≫ U.ι := by
    dsimp only [iso]
    rw [Iso.trans_hom, Category.assoc,
      AlgebraicGeometry.basicOpenIsoSpecAway_hom_SpecMap, openPreimageIso_hom_fac]
  have hiso_s : iso.hom ≫ specHom K (Localization.Away a) = (V1 0).ι ≫ U.ι ≫ specHom K R := by
    have h1 : specHom K (Localization.Away a) =
        Spec.map (CommRingCat.ofHom (algebraMap R (Localization.Away a))) ≫ specHom K R := by
      rw [← Spec.map_comp]
      exact congrArg Spec.map (by
        ext c
        exact (IsScalarTower.algebraMap_apply K R (Localization.Away a) c).symm)
    rw [h1, ← Category.assoc, hiso_fac, Category.assoc]
  have hpre : iso.hom ⁻¹ᵁ specOpen (algebraMap R (Localization.Away a) ∘ fs) =
      (V1 0).ι ⁻¹ᵁ (U.ι ⁻¹ᵁ W) := by
    rw [← Scheme.Hom.comp_preimage, ← hiso_fac, Scheme.Hom.comp_preimage]
    congr 1
    apply Opens.ext; ext (p : PrimeSpectrum (Localization.Away a))
    change p ∈ (specOpen (algebraMap R (Localization.Away a) ∘ fs) :
        Opens (PrimeSpectrum (Localization.Away a))) ↔
      PrimeSpectrum.comap (algebraMap R (Localization.Away a)) p ∈
        (specOpen fs : Opens (PrimeSpectrum R))
    rw [mem_specOpen_iff, mem_specOpen_iff]
    rfl
  exact SupportVanishesLocally.congr hpre
    (SupportVanishesLocally.of_iso iso hiso_s hopen)

end LocalEngine2Proof

section SmoothCI

variable {K : Type u} [Field K] [CharZero K]

/-- Smooth complete intersection on `Spec R` (`IsPermRegular` + free `Ω¹`-basis extending `dt_j`). -/
theorem SpecSupportVanishes.of_permRegular {R : Type u} [CommRing R] [Algebra K R]
    {c r : ℕ} (t : Fin c → R) (hreg : IsPermRegular R t)
    (b : Module.Basis (Fin c ⊕ Fin r) R (KaehlerDifferential K R))
    (hb : ∀ j : Fin c, b (Sum.inl j) = KaehlerDifferential.D K R (t j)) :
    SpecSupportVanishes K R t (2 * (c : ℤ)) := by
  let X := Spec (CommRingCat.of R)
  let sX := specHom K R
  let eSec : R ≃ₐ[K] Sec sX ⊤ :=
    { toRingEquiv := (Scheme.ΓSpecIso (CommRingCat.of R)).symm.commRingCatIsoToRingEquiv
      commutes' := fun k => by
        change ((Scheme.ΓSpecIso (CommRingCat.of R)).inv).hom (algebraMap K R k) =
          ((Scheme.ΓSpecIso (CommRingCat.of K)).inv ≫ sX.appLE ⊤ ⊤ (le_preimage_top sX ⊤)).hom k
        have hnat := Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom (algebraMap K R))
        have happ : sX.appLE ⊤ ⊤ (le_preimage_top sX ⊤) = sX.appTop := Scheme.Hom.appLE_eq_app _
        rw [happ]
        exact congrArg (fun φ => φ.hom k) hnat }
  let tSec : Fin c → Sec sX ⊤ := fun j => eSec (t j)
  have hregSec : IsPermRegular (Sec sX ⊤) tSec :=
    IsPermRegular.ringEquiv eSec.toRingEquiv hreg
  let _ : Algebra R (Sec sX ⊤) := eSec.toRingHom.toAlgebra
  have _ : IsScalarTower K R (Sec sX ⊤) :=
    IsScalarTower.of_algebraMap_eq fun k => (eSec.commutes k).symm
  let eR : R ≃ₐ[R] Sec sX ⊤ :=
    { toRingEquiv := eSec.toRingEquiv
      commutes' := fun _ => rfl }
  have _ : Algebra.FormallyEtale R (Sec sX ⊤) := Algebra.FormallyEtale.of_equiv eR
  let bSec : Module.Basis (Fin c ⊕ Fin r) (Sec sX ⊤) (KaehlerDifferential K (Sec sX ⊤)) :=
    (b.baseChange (Sec sX ⊤)).map
      (KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale K R (Sec sX ⊤))
  have hbSec : ∀ j : Fin c, bSec (Sum.inl j) = KaehlerDifferential.D K (Sec sX ⊤) (tSec j) := by
    intro j
    simp only [bSec, Module.Basis.map_apply, Module.Basis.baseChange_apply, hb j]
    have h1 := KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale_symm_D_algebraMap K R
      (Sec sX ⊤) (t j)
    exact ((LinearEquiv.symm_apply_eq _).mp h1).symm
  have hWtop : specOpen t ⊓ (⊤ : X.Opens) = ⨆ j : Fin c, X.basicOpen (secToΓ sX ⊤ (tSec j)) := by
    rw [inf_top_eq]
    apply iSup_congr fun j => ?_
    exact (AlgebraicGeometry.basicOpen_eq_of_affine (R := CommRingCat.of R) (t j)).symm
  let _ : LinearOrder (Fin c ⊕ Fin r) :=
    LinearOrder.lift' (finSumFinEquiv (m := c) (n := r)) finSumFinEquiv.injective
  intro O hOaff hO hWO n hn
  exact H_dR_support_vanish_of_permRegular_open sX (isAffineOpen_top X) tSec hregSec bSec hbSec
    hWtop hOaff le_top hO hWO n hn

end SmoothCI

end FptCech

end

universe u

theorem solution : FptCech.PurityAffine3LocalEngine2Bundle.{u} where
  SpecSupportVanishes_mono := FptCech.SpecSupportVanishes.mono
  SpecSupportVanishes_of_zeroLocus_eq := FptCech.SpecSupportVanishes.of_zeroLocus_eq
  SpecSupportVanishes_of_one_mem := FptCech.SpecSupportVanishes.of_one_mem
  SpecSupportVanishes_algEquiv := FptCech.SpecSupportVanishes.algEquiv
  SpecSupportVanishes_of_cover := FptCech.SpecSupportVanishes.of_cover
  SpecSupportVanishes_of_strat := FptCech.SpecSupportVanishes.of_strat
  SpecSupportVanishes_of_permRegular := FptCech.SpecSupportVanishes.of_permRegular
