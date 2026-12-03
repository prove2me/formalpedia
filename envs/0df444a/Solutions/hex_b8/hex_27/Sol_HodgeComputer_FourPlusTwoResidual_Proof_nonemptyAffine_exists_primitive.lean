-- Prove2me | solution 1 for HodgeComputer.FourPlusTwoResidual.Proof.nonemptyAffine_exists_primitive
-- status  : ACCEPTED   (prove)
-- author  : @benediamond
-- created : 2026-12-02T19:05:34.481982+00:00
-- url     : https://prove2.me/submissions/2642d58a-f569-49e5-a8be-23cc775c7004

import Definitions.hex_f9.hex_33.Def_HodgeComputerFPT_CyclicHomotopyAPI
import Definitions.hex_ff.hex_6c.Def_HodgeComputerFormal_CechDeRham_ComplexAPI

set_option autoImplicit false

noncomputable section

open AlgebraicGeometry CategoryTheory HodgeComputer.CechDeRham FptCyclicHomotopy

namespace FptNonemptyAffine

universe u

section AffineSubopenExactness

variable {L : Type u} [Field L]

private lemma algEquiv_deRhamComplexMap_isQuasiIso_aux {A B : Type u} [CommRing A] [CommRing B]
    [Algebra L A] [Algebra L B] (e : A ≃ₐ[L] B) :
    (deRhamComplexMap e.toAlgHom).IsQuasiIso := by
  have hL : (deRhamComplexMap e.symm.toAlgHom).comp (deRhamComplexMap e.toAlgHom) =
      KChainMap.id _ := by
    apply KChainMap.ext; intro n; cases n with
    | negSucc _ => exact LinearMap.ext fun _ => rfl
    | ofNat p =>
      apply LinearMap.ext; intro x
      let x' : deRhamModule L A p := x
      have h1 : e.symm.toAlgHom.comp e.toAlgHom = AlgHom.id L A := by
        ext a; exact e.symm_apply_apply a
      change deRhamMap e.symm.toAlgHom p (deRhamMap e.toAlgHom p x') = x'
      rw [← LinearMap.comp_apply, ← deRhamMap_comp, h1, deRhamMap_id, LinearMap.id_apply]
  have hR : (deRhamComplexMap e.toAlgHom).comp (deRhamComplexMap e.symm.toAlgHom) =
      KChainMap.id _ := by
    apply KChainMap.ext; intro n; cases n with
    | negSucc _ => exact LinearMap.ext fun _ => rfl
    | ofNat p =>
      apply LinearMap.ext; intro y
      let y' : deRhamModule L B p := y
      have h1 : e.toAlgHom.comp e.symm.toAlgHom = AlgHom.id L B := by
        ext b; exact e.apply_symm_apply b
      change deRhamMap e.toAlgHom p (deRhamMap e.symm.toAlgHom p y') = y'
      rw [← LinearMap.comp_apply, ← deRhamMap_comp, h1, deRhamMap_id, LinearMap.id_apply]
  intro n
  refine Function.bijective_iff_has_inverse.mpr ⟨(deRhamComplexMap e.symm.toAlgHom).mapH n, ?_, ?_⟩
  · intro x
    have h := LinearMap.congr_fun (congrArg (fun ψ => ψ.mapH n) hL) x
    simpa only [KChainMap.mapH_comp, KChainMap.mapH_id, LinearMap.comp_apply, LinearMap.id_apply] using h
  · intro y
    have h := LinearMap.congr_fun (congrArg (fun ψ => ψ.mapH n) hR) y
    simpa only [KChainMap.mapH_comp, KChainMap.mapH_id, LinearMap.comp_apply, LinearMap.id_apply] using h

/-- Canonical identification `Sec sX U ≃ₐ[L] Sec (U.ι ≫ sX) ⊤` for any open `U ⊆ X`. -/
def openSecTopEquiv {X : Scheme.{u}} {sX : X ⟶ Spec (CommRingCat.of L)} (U : X.Opens) :
    Sec sX U ≃ₐ[L] Sec (U.ι ≫ sX) ⊤ :=
  secEquivOfOpenImmersion sX U ⊤ U (by
    rw [← Scheme.Opens.ι_preimage_self U, Scheme.Hom.image_preimage_eq_opensRange_inf,
      Scheme.Opens.opensRange_ι, inf_idem])

lemma openSecTopEquiv_apply {X : Scheme.{u}} {sX : X ⟶ Spec (CommRingCat.of L)} (U : X.Opens)
    (y : Sec sX U) :
    openSecTopEquiv U y =
      secPullback (sX := U.ι ≫ sX) (f := U.ι) rfl (by rw [Scheme.Opens.ι_preimage_self]) y :=
  rfl

/-- Functoriality of the affine de Rham-to-Čech–de Rham isomorphism under an inclusion `U ≤ V`
of affine opens in a separated `L`-scheme `X`. -/
theorem openImmersion_H_dR_pullback_eq_of_le
    {X : Scheme.{u}} {sX : X ⟶ Spec (CommRingCat.of L)}
    (U V : X.Opens) (hle : U ≤ V)
    [IsAffine U.toScheme] [IsAffine V.toScheme]
    [U.toScheme.IsSeparated] [V.toScheme.IsSeparated]
    {sV : V.toScheme ⟶ Spec (CommRingCat.of L)} (hsV : V.ι ≫ sX = sV)
    {jUV : U.toScheme ⟶ V.toScheme} (hjUV_ι : jUV ≫ V.ι = U.ι) (hjUV : jUV ≫ sV = U.ι ≫ sX)
    (hU : Nonempty (FinAffineCover U.toScheme))
    (hV : Nonempty (FinAffineCover V.toScheme))
    (WV : FinAffineCover V.toScheme)
    (hleTopV : (⊤ : V.toScheme.Opens) ≤ V.ι ⁻¹ᵁ V)
    (eTopV : Sec sX V ≃ₐ[L] Sec sV ⊤)
    (heTopV : ∀ y, eTopV y = secPullback hsV hleTopV y)
    (hIsoV : (deRhamComplexMap eTopV.toAlgHom).IsQuasiIso)
    (n : ℤ)
    (equivV : (deRhamComplex L (Sec sX V)).H n ≃ₗ[L] H_dR sV hV n)
    (hequivV : equivV = (((hIsoV.equiv n).trans
      ((cechDeRhamAug_isQuasiIso sV WV).equiv n)).trans (H_dR_equiv sV hV WV n)))
    (x : (deRhamComplex L (Sec sX V)).H n) :
    H_dR_pullback hjUV hU hV n (equivV x) =
      H_dR_equiv (U.ι ≫ sX) hU (FinAffineCover.ofAffine U.toScheme) n
        ((cechDeRhamAug (U.ι ≫ sX) (FinAffineCover.ofAffine U.toScheme)).mapH n
          ((deRhamComplexMap (openSecTopEquiv U).toAlgHom).mapH n
            ((deRhamComplexMap (secRes sX hle)).mapH n x))) := by
  subst hequivV
  -- Step 1: replace `WV` by the 1-open affine cover `ofAffine V.toScheme`.
  have hV0 :
      ((((hIsoV.equiv n).trans
        ((cechDeRhamAug_isQuasiIso sV WV).equiv n)).trans
        (H_dR_equiv sV hV WV n))) x =
      H_dR_equiv sV hV (FinAffineCover.ofAffine V.toScheme) n
        ((cechDeRhamAug sV (FinAffineCover.ofAffine V.toScheme)).mapH n
          ((deRhamComplexMap eTopV.toAlgHom).mapH n x)) := by
    dsimp only [LinearEquiv.trans_apply]
    let ρ0 : Fin WV.m → Fin (FinAffineCover.ofAffine V.toScheme).m :=
      fun _ => ⟨0, show 0 < (FinAffineCover.ofAffine V.toScheme).m from Nat.zero_lt_one⟩
    have hρ0 : ∀ i : Fin WV.m, WV.open_ i ≤ (FinAffineCover.ofAffine V.toScheme).open_ (ρ0 i) :=
      fun _ => le_top
    have href : (refinementMap sV (FinAffineCover.ofAffine V.toScheme) WV ρ0 hρ0).comp
        (cechDeRhamAug sV (FinAffineCover.ofAffine V.toScheme)) =
        cechDeRhamAug sV WV := by
      apply KChainMap.ext; intro m; cases m with
      | negSucc _ => exact LinearMap.ext fun _ => rfl
      | ofNat k =>
        refine LinearMap.ext fun η => ?_
        funext p q h α
        cases q with
        | succ _ => exact map_zero (deRhamSecRes sV _ p)
        | zero =>
          have hp : p = k := by have := h.down; omega
          subst hp
          let η' : deRhamModule L (Sec sV ⊤) p := η
          let c0 : (cechDeRhamBicomplex sV (FinAffineCover.ofAffine V.toScheme)).totObj p :=
            (cechDeRhamAug sV (FinAffineCover.ofAffine V.toScheme)).f (Int.ofNat p) η
          have href_ap := refinementMap_apply sV (FinAffineCover.ofAffine V.toScheme) WV ρ0 hρ0
            p p 0 h c0 α
          exact href_ap.trans (deRhamSecRes_comp_apply sV _ _ p η')
    have hrefH := LinearMap.congr_fun (congrArg (fun ψ => ψ.mapH n) href)
      ((deRhamComplexMap eTopV.toAlgHom).mapH n x)
    rw [KChainMap.mapH_comp, refinementMap_mapH_eq_coverIso] at hrefH
    change H_dR_equiv sV hV WV n
      ((cechDeRhamAug sV WV).mapH n ((deRhamComplexMap eTopV.toAlgHom).mapH n x)) = _
    rw [← hrefH]
    have hc := LinearEquiv.congr_fun
      (H_dR_equiv_comp_coverIso sV hV (FinAffineCover.ofAffine V.toScheme) WV n)
      ((cechDeRhamAug sV (FinAffineCover.ofAffine V.toScheme)).mapH n
        ((deRhamComplexMap eTopV.toAlgHom).mapH n x))
    simpa [LinearEquiv.trans_apply] using hc
  rw [hV0, H_dR_pullback_eq_pullbackChainMap hjUV hU hV (FinAffineCover.ofAffine U.toScheme)
    (FinAffineCover.ofAffine V.toScheme) id (fun _ => le_refl _) n]
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply]
  congr 1
  -- Step 2: compare the two chain maps `Ω•(Sec sX V) → Tot(Č•(ofAffine U, Ω•))`.
  have heTopV_alg : eTopV.toAlgHom = secPullback hsV hleTopV := AlgHom.ext heTopV
  have hleTopU : (⊤ : U.toScheme.Opens) ≤ U.ι ⁻¹ᵁ U := by rw [Scheme.Opens.ι_preimage_self]
  have heTopU_alg : (openSecTopEquiv U).toAlgHom =
      secPullback (sX := U.ι ≫ sX) (f := U.ι) rfl hleTopU :=
    AlgHom.ext (openSecTopEquiv_apply U)
  have hchain_eq :
      (pullbackChainMap hjUV (FinAffineCover.ofAffine U.toScheme)
          (FinAffineCover.ofAffine V.toScheme) id (fun _ => le_refl _)).comp
        ((cechDeRhamAug sV (FinAffineCover.ofAffine V.toScheme)).comp
          (deRhamComplexMap eTopV.toAlgHom)) =
      (cechDeRhamAug (U.ι ≫ sX) (FinAffineCover.ofAffine U.toScheme)).comp
        ((deRhamComplexMap (openSecTopEquiv U).toAlgHom).comp
          (deRhamComplexMap (secRes sX hle))) := by
    apply KChainMap.ext; intro m; cases m with
    | negSucc _ => exact LinearMap.ext fun _ => rfl
    | ofNat k =>
      refine LinearMap.ext fun η => ?_
      funext p q h α
      cases q with
      | succ _ => exact map_zero (deRhamMap (secPullback hjUV _) p)
      | zero =>
        have hp : p = k := by have := h.down; omega
        subst hp
        let η' : deRhamModule L (Sec sX V) p := η
        change deRhamMap (secPullback hjUV _) p
            (deRhamMap (secRes sV _) p (deRhamMap eTopV.toAlgHom p η')) =
          deRhamMap (secRes (U.ι ≫ sX) _) p
            (deRhamMap (openSecTopEquiv U).toAlgHom p (deRhamMap (secRes sX hle) p η'))
        simp only [← LinearMap.comp_apply, ← deRhamMap_comp, heTopV_alg, heTopU_alg]
        have hle_j : (FinAffineCover.ofAffine U.toScheme).inter α ≤
            jUV ⁻¹ᵁ (FinAffineCover.ofAffine V.toScheme).inter (id ∘ α) := by
          intro y _
          exact (mem_opensInter (FinAffineCover.ofAffine V.toScheme).open_ (id ∘ α)
            (jUV.base y)).mpr (fun _ => trivial)
        have hsecRes_pb : ∀ {A' B' : Scheme.{u}} {sA' : A' ⟶ Spec (CommRingCat.of L)}
            {sB' : B' ⟶ Spec (CommRingCat.of L)} {f : A' ⟶ B'} (hf : f ≫ sB' = sA')
            {U₁ U₂ : A'.Opens} {V₁ : B'.Opens} (h12 : U₁ ≤ U₂) (h2V : U₂ ≤ f ⁻¹ᵁ V₁),
            (secRes sA' h12).comp (secPullback hf h2V) = secPullback hf (h12.trans h2V) := by
          intro A' B' sA' sB' f hf U₁ U₂ V₁ h12 h2V
          ext z
          change (A'.presheaf.map (homOfLE h12).op).hom ((f.appLE V₁ U₂ h2V).hom z) =
            (f.appLE V₁ U₁ (h12.trans h2V)).hom z
          have hmap := Scheme.Hom.appLE_map f h2V (homOfLE h12).op
          exact congrArg (fun ψ => ψ.hom z) hmap
        have hpb_comp : ∀ {A' B' C' : Scheme.{u}}
            {sA' : A' ⟶ Spec (CommRingCat.of L)} {sB' : B' ⟶ Spec (CommRingCat.of L)}
            {sC' : C' ⟶ Spec (CommRingCat.of L)}
            {f : A' ⟶ B'} {g : B' ⟶ C'} (hf : f ≫ sB' = sA') (hg : g ≫ sC' = sB')
            {UA : A'.Opens} {UB : B'.Opens} {UC : C'.Opens}
            (hAB : UA ≤ f ⁻¹ᵁ UB) (hBC : UB ≤ g ⁻¹ᵁ UC),
            (secPullback hf hAB).comp (secPullback hg hBC) =
              secPullback (f := f ≫ g) (by rw [Category.assoc, hg, hf])
                (hAB.trans (Scheme.Hom.preimage_mono f hBC)) := by
          intro A' B' C' sA' sB' sC' f g hf hg UA UB UC hAB hBC
          ext z
          change (f.appLE UB UA hAB).hom ((g.appLE UC UB hBC).hom z) =
            ((f ≫ g).appLE UC UA (hAB.trans (Scheme.Hom.preimage_mono f hBC))).hom z
          have hmap := Scheme.Hom.comp_appLE f g UC UA (hAB.trans (Scheme.Hom.preimage_mono f hBC))
          have h1 : g.appLE UC UB hBC ≫ f.appLE UB UA hAB =
              (f ≫ g).appLE UC UA (hAB.trans (Scheme.Hom.preimage_mono f hBC)) := by
            rw [hmap, Scheme.Hom.appLE, Category.assoc]
            congr 1
            exact Scheme.Hom.map_appLE f hAB (homOfLE hBC).op
          exact congrArg (fun ψ => ψ.hom z) h1
        have hLHS :
            (secPullback hjUV hle_j).comp
              ((secRes sV (le_top : (FinAffineCover.ofAffine V.toScheme).inter (id ∘ α) ≤ ⊤)).comp
                (secPullback hsV hleTopV)) =
            secPullback (f := jUV ≫ V.ι) (by rw [Category.assoc, hsV, hjUV])
              (hle_j.trans (Scheme.Hom.preimage_mono jUV (le_top.trans hleTopV))) := by
          rw [hsecRes_pb, hpb_comp]
        have hRHS :
            (secRes (U.ι ≫ sX) (le_top : (FinAffineCover.ofAffine U.toScheme).inter α ≤ ⊤)).comp
              ((secPullback (sX := U.ι ≫ sX) (f := U.ι) rfl hleTopU).comp (secRes sX hle)) =
            secPullback (f := U.ι) (sX := U.ι ≫ sX) rfl
              (le_top.trans (hleTopU.trans (Scheme.Hom.preimage_mono U.ι hle))) := by
          rw [← AlgHom.comp_assoc, hsecRes_pb]
          ext y
          change (U.ι.appLE U ((FinAffineCover.ofAffine U.toScheme).inter α) _).hom
              ((X.presheaf.map (homOfLE hle).op).hom y) =
            (U.ι.appLE V ((FinAffineCover.ofAffine U.toScheme).inter α) _).hom y
          have hmap := Scheme.Hom.map_appLE U.ι
            ((le_top : (FinAffineCover.ofAffine U.toScheme).inter α ≤ ⊤).trans hleTopU)
            (homOfLE hle).op
          exact congrArg (fun ψ => ψ.hom y) hmap
        have hcongr : ∀ {f1 f2 : U.toScheme ⟶ X} (hfg : f1 = f2)
            (hsf : f1 ≫ sX = U.ι ≫ sX) (hsg : f2 ≫ sX = U.ι ≫ sX)
            (hle1 : (FinAffineCover.ofAffine U.toScheme).inter α ≤ f1 ⁻¹ᵁ V)
            (hle2 : (FinAffineCover.ofAffine U.toScheme).inter α ≤ f2 ⁻¹ᵁ V),
            secPullback hsf hle1 = secPullback hsg hle2 := by
          intro f1 f2 hfg; subst hfg; intro _ _ _ _; rfl
        exact congrArg (fun ψ => deRhamMap ψ p η')
          (hLHS.trans ((hcongr hjUV_ι _ _ _ _).trans hRHS.symm))
  have hmap := LinearMap.congr_fun (congrArg (fun ψ => ψ.mapH n) hchain_eq) x
  simpa only [KChainMap.mapH_comp, LinearMap.comp_apply] using hmap

/-- **Affine Subopen Exactness Extraction on `openTH`:**
If a closed `(p + 1)`-form `ω ∈ Ω^{p+1}(Sec sT (openTH hS.isHomog))` yields a class in
`H^{p+1}_{dR}(openTH)` whose Čech–de Rham pullback to an affine subopen `U ≤ openTH` vanishes,
then `deRhamSecRes sT hle (p + 1) ω = deRhamDiff L (Sec sT U) p η` for some `p`-form `η`. -/
theorem exists_primitive_on_affine_subopen_of_pullback_openTH_eq_zero [CharZero L]
    {H : MvPolynomial (Fin 4) L} (hS : SmoothSextic L H)
    (U : (CyclicThreefold L H hS.isHomog).Opens) (hle : U ≤ openTH hS.isHomog)
    [IsAffine U.toScheme] [U.toScheme.IsSeparated]
    (hU : Nonempty (FinAffineCover U.toScheme))
    (j₀ : U.toScheme ⟶ (openTH hS.isHomog).toScheme)
    (hj₀_ι : j₀ ≫ (openTH hS.isHomog).ι = U.ι)
    (hj₀ : j₀ ≫ sTH hS.isHomog = U.ι ≫ sT L H hS.isHomog)
    (p : ℕ)
    (ω : deRhamModule L (Sec (sT L H hS.isHomog) (openTH hS.isHomog)) (p + 1))
    (hω : (deRhamComplex L (Sec (sT L H hS.isHomog) (openTH hS.isHomog))).d
        (Int.ofNat (p + 1)) ω = 0)
    (hzero : H_dR_pullback hj₀ hU (openTHHasFinAffineCover hS.isHomog) (Int.ofNat (p + 1))
        (openTH_H_dR_equiv hS (Int.ofNat (p + 1))
          ((deRhamComplex L (Sec (sT L H hS.isHomog) (openTH hS.isHomog))).mkH
            (Int.ofNat (p + 1)) ω hω)) = 0) :
    ∃ η : deRhamModule L (Sec (sT L H hS.isHomog) U) p,
      deRhamSecRes (sT L H hS.isHomog) hle (p + 1) ω =
        deRhamDiff L (Sec (sT L H hS.isHomog) U) p η := by
  let x := (deRhamComplex L (Sec (sT L H hS.isHomog) (openTH hS.isHomog))).mkH
    (Int.ofNat (p + 1)) ω hω
  have hnat := openImmersion_H_dR_pullback_eq_of_le U (openTH hS.isHomog) hle
    rfl hj₀_ι hj₀ hU (openTHHasFinAffineCover hS.isHomog) (smoothCover16TH hS)
    (by rw [Scheme.Opens.ι_preimage_self]) (openTHSecTopEquiv hS.isHomog)
    (fun _ => rfl) _ (Int.ofNat (p + 1)) (openTH_H_dR_equiv hS (Int.ofNat (p + 1))) rfl x
  have hnat0 : H_dR_equiv (U.ι ≫ sT L H hS.isHomog) hU (FinAffineCover.ofAffine U.toScheme)
      (Int.ofNat (p + 1))
      ((cechDeRhamAug (U.ι ≫ sT L H hS.isHomog) (FinAffineCover.ofAffine U.toScheme)).mapH
        (Int.ofNat (p + 1))
        ((deRhamComplexMap (openSecTopEquiv U).toAlgHom).mapH (Int.ofNat (p + 1))
          ((deRhamComplexMap (secRes (sT L H hS.isHomog) hle)).mapH (Int.ofNat (p + 1)) x))) = 0 :=
    hnat.symm.trans hzero
  have h1 : (cechDeRhamAug (U.ι ≫ sT L H hS.isHomog) (FinAffineCover.ofAffine U.toScheme)).mapH
      (Int.ofNat (p + 1))
      ((deRhamComplexMap (openSecTopEquiv U).toAlgHom).mapH (Int.ofNat (p + 1))
        ((deRhamComplexMap (secRes (sT L H hS.isHomog) hle)).mapH (Int.ofNat (p + 1)) x)) = 0 :=
    (H_dR_equiv (U.ι ≫ sT L H hS.isHomog) hU (FinAffineCover.ofAffine U.toScheme)
      (Int.ofNat (p + 1))).injective (hnat0.trans (map_zero _).symm)
  have h2 : (deRhamComplexMap (openSecTopEquiv U).toAlgHom).mapH (Int.ofNat (p + 1))
      ((deRhamComplexMap (secRes (sT L H hS.isHomog) hle)).mapH (Int.ofNat (p + 1)) x) = 0 :=
    (cechDeRhamAug_isQuasiIso (U.ι ≫ sT L H hS.isHomog)
      (FinAffineCover.ofAffine U.toScheme) (Int.ofNat (p + 1))).1
      (h1.trans (map_zero _).symm)
  have h3 : (deRhamComplexMap (secRes (sT L H hS.isHomog) hle)).mapH (Int.ofNat (p + 1)) x = 0 :=
    (algEquiv_deRhamComplexMap_isQuasiIso_aux (openSecTopEquiv U) (Int.ofNat (p + 1))).1
      (h2.trans (map_zero _).symm)
  -- Unpack `mapH (mkH ω) = 0` into `deRhamSecRes ω ∈ boundaries (p + 1)`.
  have hclosed_res : (deRhamComplex L (Sec (sT L H hS.isHomog) U)).d (Int.ofNat (p + 1))
      (deRhamSecRes (sT L H hS.isHomog) hle (p + 1) ω) = 0 := by
    have hcomm := LinearMap.congr_fun
      ((deRhamComplexMap (secRes (sT L H hS.isHomog) hle)).comm (Int.ofNat (p + 1))) ω
    exact hcomm.trans (by
      change (deRhamComplexMap (secRes (sT L H hS.isHomog) hle)).f (Int.ofNat (p + 1) + 1)
        ((deRhamComplex L (Sec (sT L H hS.isHomog) (openTH hS.isHomog))).d (Int.ofNat (p + 1)) ω) = 0
      rw [hω, map_zero])
  have hmk0 : (deRhamComplex L (Sec (sT L H hS.isHomog) U)).mkH (Int.ofNat (p + 1))
      (deRhamSecRes (sT L H hS.isHomog) hle (p + 1) ω) hclosed_res = 0 := h3
  have hbd : (deRhamSecRes (sT L H hS.isHomog) hle (p + 1) ω :
        (deRhamComplex L (Sec (sT L H hS.isHomog) U)).obj ((Int.ofNat p) + 1)) ∈
      (deRhamComplex L (Sec (sT L H hS.isHomog) U)).boundaries ((Int.ofNat p) + 1) :=
    (KComplex.mkH_eq_zero_iff (deRhamComplex L (Sec (sT L H hS.isHomog) U))
      (Int.ofNat (p + 1)) _ hclosed_res).mp hmk0
  obtain ⟨η, hη⟩ := (KComplex.mem_boundaries_succ_iff
    (deRhamComplex L (Sec (sT L H hS.isHomog) U)) (Int.ofNat p) _).mp hbd
  exact ⟨η, hη.symm⟩

end AffineSubopenExactness

end FptNonemptyAffine

end

open AlgebraicGeometry CategoryTheory HodgeComputer.CechDeRham FptCyclicHomotopy

universe u

theorem solution {L : Type u} [Field L] [CharZero L]
    {H : MvPolynomial (Fin 4) L} (hS : SmoothSextic L H)
    (U : (CyclicThreefold L H hS.isHomog).Opens) (hle : U ≤ openTH hS.isHomog)
    [IsAffine U.toScheme] [U.toScheme.IsSeparated]
    (hU : Nonempty (FinAffineCover U.toScheme))
    (j₀ : U.toScheme ⟶ (openTH hS.isHomog).toScheme)
    (hj₀_ι : j₀ ≫ (openTH hS.isHomog).ι = U.ι)
    (hj₀ : j₀ ≫ sTH hS.isHomog = U.ι ≫ sT L H hS.isHomog)
    (p : ℕ)
    (ω : deRhamModule L (Sec (sT L H hS.isHomog) (openTH hS.isHomog)) (p + 1))
    (hω : (deRhamComplex L (Sec (sT L H hS.isHomog) (openTH hS.isHomog))).d
        (Int.ofNat (p + 1)) ω = 0)
    (hzero : H_dR_pullback hj₀ hU (openTHHasFinAffineCover hS.isHomog) (Int.ofNat (p + 1))
        (openTH_H_dR_equiv hS (Int.ofNat (p + 1))
          ((deRhamComplex L (Sec (sT L H hS.isHomog) (openTH hS.isHomog))).mkH
            (Int.ofNat (p + 1)) ω hω)) = 0) :
    ∃ η : deRhamModule L (Sec (sT L H hS.isHomog) U) p,
      deRhamSecRes (sT L H hS.isHomog) hle (p + 1) ω =
        deRhamDiff L (Sec (sT L H hS.isHomog) U) p η :=
  FptNonemptyAffine.exists_primitive_on_affine_subopen_of_pullback_openTH_eq_zero
    hS U hle hU j₀ hj₀_ι hj₀ p ω hω hzero
