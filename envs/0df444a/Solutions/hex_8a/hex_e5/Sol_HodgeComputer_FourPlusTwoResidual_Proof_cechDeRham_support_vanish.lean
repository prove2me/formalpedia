-- Prove2me | solution 1 for HodgeComputer.FourPlusTwoResidual.Proof.cechDeRham_support_vanish
-- status  : ACCEPTED   (prove)
-- author  : @benediamond
-- created : 2026-12-02T16:24:10.139048+00:00
-- url     : https://prove2.me/submissions/c68e8cff-ce57-47ab-a4d6-96a8c658fa93

import Definitions.hex_26.hex_59.Def_HodgeComputerFormal_CechDeRham_SupportExcisionAPI
import Definitions.hex_d2.hex_a3.Def_HodgeComputerFormal_CechDeRham_SupportExcisionHelpers

set_option autoImplicit false

noncomputable section

open CategoryTheory AlgebraicGeometry Opposite TopologicalSpace

namespace HodgeComputer.CechDeRham

universe u

section SupportVanishProof

variable {K : Type u} [CommRing K]

theorem H_dR_support_mayer_vietoris_vanish {X : Scheme.{u}} [X.IsSeparated]
    (sX : X ⟶ Spec (CommRingCat.of K)) {W V₁ V₂ : X.Opens} (hcov : W ⊔ V₁ ⊔ V₂ = ⊤)
    (hX : Nonempty (FinAffineCover X)) (hW : Nonempty (FinAffineCover W.toScheme))
    (hV₁ : Nonempty (FinAffineCover V₁.toScheme)) (hV₂ : Nonempty (FinAffineCover V₂.toScheme))
    (n : ℤ)
    (h1 : ∀ hWV₁ : Nonempty (FinAffineCover (W ⊓ V₁).toScheme),
      Subsingleton (H_dR_support (j := X.homOfLE (inf_le_right : W ⊓ V₁ ≤ V₁))
        (sX := V₁.ι ≫ sX) (by rw [← Category.assoc, Scheme.homOfLE_ι]) hV₁ hWV₁ n))
    (h2 : ∀ hWV₂ : Nonempty (FinAffineCover (W ⊓ V₂).toScheme),
      Subsingleton (H_dR_support (j := X.homOfLE (inf_le_right : W ⊓ V₂ ≤ V₂))
        (sX := V₂.ι ≫ sX) (by rw [← Category.assoc, Scheme.homOfLE_ι]) hV₂ hWV₂ n))
    (h12 : ∀ (hV₁₂ : Nonempty (FinAffineCover (V₁ ⊓ V₂).toScheme))
        (hWV₁₂ : Nonempty (FinAffineCover (W ⊓ (V₁ ⊓ V₂)).toScheme)),
      Subsingleton (H_dR_support (j := X.homOfLE (inf_le_right : W ⊓ (V₁ ⊓ V₂) ≤ V₁ ⊓ V₂))
        (sX := (V₁ ⊓ V₂).ι ≫ sX) (by rw [← Category.assoc, Scheme.homOfLE_ι]) hV₁₂ hWV₁₂ (n - 1))) :
    Subsingleton (H_dR_support (j := W.ι) (sX := sX) rfl hX hW n) := by
  let W' : X.Opens := W ⊔ V₁
  have hW' : Nonempty (FinAffineCover W'.toScheme) :=
    ⟨(Classical.choice hW).sumOpens (Classical.choice hV₁)⟩
  have hW'V₂ : W' ⊔ V₂ = ⊤ := hcov
  -- 1. `H^n(W', W) = 0` via Excision on `W' = W ⊔ V₁` + `h1`!
  have hW'_W : Subsingleton (H_dR_support (j := X.homOfLE (le_sup_left : W ≤ W'))
      (sX := W'.ι ≫ sX) (by rw [← Category.assoc, Scheme.homOfLE_ι]) hW' hW n) := by
    let Ua : W'.toScheme.Opens := W'.ι ⁻¹ᵁ W
    let Va : W'.toScheme.Opens := W'.ι ⁻¹ᵁ V₁
    have hUaVa : Ua ⊔ Va = ⊤ := by
      apply Opens.ext; ext x; exact ⟨fun _ => trivial, fun _ => x.2⟩
    let eW := preimageOpensIsoOfLE (le_sup_left : W ≤ W')
    let eV₁ := preimageOpensIsoOfLE (le_sup_right : V₁ ≤ W')
    let eWV₁ := preimageInfOpensIso W (le_sup_right : V₁ ≤ W')
    have hUa : Nonempty (FinAffineCover Ua.toScheme) := ⟨(Classical.choice hW).pullbackIso eW⟩
    have hVa : Nonempty (FinAffineCover Va.toScheme) := ⟨(Classical.choice hV₁).pullbackIso eV₁⟩
    have hWV₁_cov : Nonempty (FinAffineCover (W ⊓ V₁).toScheme) :=
      ⟨(Classical.choice hW).interOpens (Classical.choice hV₁)⟩
    have hUaVa_cov : Nonempty (FinAffineCover (Ua ⊓ Va).toScheme) :=
      ⟨(Classical.choice hWV₁_cov).pullbackIso eWV₁⟩
    let iso1 := H_dR_support_iso (sX₁ := W'.ι ≫ sX) (sX₂ := W'.ι ≫ sX)
      (sU₁ := Ua.ι ≫ W'.ι ≫ sX) (sU₂ := W.ι ≫ sX)
      (j₁ := Ua.ι) (j₂ := X.homOfLE (le_sup_left : W ≤ W'))
      rfl (by rw [← Category.assoc, Scheme.homOfLE_ι])
      (Iso.refl W'.toScheme) eW (Category.id_comp _)
      (by rw [← Category.assoc, preimageOpensIsoOfLE_hom_fac, Category.assoc])
      (by simp only [Iso.refl_hom, Category.comp_id]; exact preimageOpensIsoOfLE_hom_homOfLE _) hW' hW' hUa hW n
    let iso2 := H_dR_support_excision (W'.ι ≫ sX) hUaVa hW' hUa hVa hUaVa_cov n
    let iso3 := H_dR_support_iso (sX₁ := Va.ι ≫ W'.ι ≫ sX) (sX₂ := V₁.ι ≫ sX)
      (sU₁ := (Ua ⊓ Va).ι ≫ W'.ι ≫ sX) (sU₂ := (W ⊓ V₁).ι ≫ sX)
      (j₁ := W'.toScheme.homOfLE (inf_le_right : Ua ⊓ Va ≤ Va))
      (j₂ := X.homOfLE (inf_le_right : W ⊓ V₁ ≤ V₁))
      (by rw [← Category.assoc, Scheme.homOfLE_ι]) (by rw [← Category.assoc, Scheme.homOfLE_ι])
      eV₁ eWV₁ (by rw [← Category.assoc, preimageOpensIsoOfLE_hom_fac, Category.assoc])
      (by rw [← Category.assoc, preimageInfOpensIso_hom_fac, Category.assoc])
      (by rw [← cancel_mono V₁.ι, Category.assoc, Category.assoc, Scheme.homOfLE_ι,
          preimageOpensIsoOfLE_hom_fac, preimageInfOpensIso_hom_fac, ← Category.assoc,
          Scheme.homOfLE_ι]) hVa hV₁ hUaVa_cov hWV₁_cov n
    exact @Equiv.subsingleton _ _ (iso1.trans (iso2.trans iso3.symm)).toEquiv (h1 hWV₁_cov)
  -- 2. `H^n(X, W') = 0` via Excision on `X = W' ⊔ V₂`, stratification `W ⊓ V₂ ≤ W' ⊓ V₂ ≤ V₂`,
  --    and Excision on `W' ⊓ V₂ = (W ⊓ V₂) ⊔ (V₁ ⊓ V₂)`!
  have hX_W' : Subsingleton (H_dR_support (j := W'.ι) (sX := sX) rfl hX hW' n) := by
    have hW'V₂_cov : Nonempty (FinAffineCover (W' ⊓ V₂).toScheme) :=
      ⟨(Classical.choice hW').interOpens (Classical.choice hV₂)⟩
    have hWV₂_cov : Nonempty (FinAffineCover (W ⊓ V₂).toScheme) :=
      ⟨(Classical.choice hW).interOpens (Classical.choice hV₂)⟩
    have hV₁₂_cov : Nonempty (FinAffineCover (V₁ ⊓ V₂).toScheme) :=
      ⟨(Classical.choice hV₁).interOpens (Classical.choice hV₂)⟩
    have hWV₁₂_cov : Nonempty (FinAffineCover (W ⊓ (V₁ ⊓ V₂)).toScheme) :=
      ⟨(Classical.choice hW).interOpens (Classical.choice hV₁₂_cov)⟩
    let isoExc := H_dR_support_excision sX hW'V₂ hX hW' hV₂ hW'V₂_cov n
    -- Need `H^n(V₂, W' ⊓ V₂) = 0`: follows from `H^n(V₂, W ⊓ V₂) = 0` (`h2`) and
    -- `H^{n-1}(W' ⊓ V₂, W ⊓ V₂) = 0` (via Excision + `h12`) by `H_dR_support_vanish_left_of_strat`!
    have hmid : Subsingleton (H_dR_support
        (j := X.homOfLE (inf_le_inf_right V₂ (le_sup_left : W ≤ W')))
        (sX := (W' ⊓ V₂).ι ≫ sX) (by rw [← Category.assoc, Scheme.homOfLE_ι])
        hW'V₂_cov hWV₂_cov (n - 1)) := by
      let O := W' ⊓ V₂
      let Ub : O.toScheme.Opens := O.ι ⁻¹ᵁ (W ⊓ V₂)
      let Vb : O.toScheme.Opens := O.ι ⁻¹ᵁ (V₁ ⊓ V₂)
      have hUbVb : Ub ⊔ Vb = ⊤ := by
        apply Opens.ext; ext x
        change x.1 ∈ W ⊓ V₂ ∨ x.1 ∈ V₁ ⊓ V₂ ↔ True
        exact ⟨fun _ => trivial, fun _ => x.2.1.imp (fun hw => ⟨hw, x.2.2⟩) (fun hv => ⟨hv, x.2.2⟩)⟩
      let eWV₂ := preimageOpensIsoOfLE (inf_le_inf_right V₂ (le_sup_left : W ≤ W'))
      let eV₁₂ := preimageOpensIsoOfLE (inf_le_inf_right V₂ (le_sup_right : V₁ ≤ W'))
      have hcap : (W ⊓ V₂) ⊓ (V₁ ⊓ V₂) = W ⊓ (V₁ ⊓ V₂) := by
        apply Opens.ext; ext x; change (x ∈ W ∧ x ∈ V₂) ∧ (x ∈ V₁ ∧ x ∈ V₂) ↔ x ∈ W ∧ (x ∈ V₁ ∧ x ∈ V₂)
        tauto
      let eWV₁₂ : (Ub ⊓ Vb).toScheme ≅ (W ⊓ (V₁ ⊓ V₂)).toScheme :=
        IsOpenImmersion.isoOfRangeEq ((Ub ⊓ Vb).ι ≫ O.ι) (W ⊓ (V₁ ⊓ V₂)).ι (by
          have hrange : ((Ub ⊓ Vb).ι ≫ O.ι).opensRange = (W ⊓ (V₁ ⊓ V₂)).ι.opensRange := by
            rw [Scheme.Hom.opensRange_comp, Scheme.Opens.opensRange_ι]
            have hpre : Ub ⊓ Vb = O.ι ⁻¹ᵁ ((W ⊓ V₂) ⊓ (V₁ ⊓ V₂)) := rfl
            rw [hpre, hcap, Scheme.Hom.image_preimage_eq_opensRange_inf, Scheme.Opens.opensRange_ι,
                Scheme.Opens.opensRange_ι,
                inf_eq_right.mpr (le_inf (inf_le_left.trans le_sup_left) (inf_le_right.trans inf_le_right))]
          exact (Scheme.Hom.coe_opensRange _).symm.trans
            ((congrArg (fun S : X.Opens => (S : Set X)) hrange).trans (Scheme.Hom.coe_opensRange _)))
      have heWV₁₂_fac : eWV₁₂.hom ≫ (W ⊓ (V₁ ⊓ V₂)).ι = (Ub ⊓ Vb).ι ≫ O.ι :=
        IsOpenImmersion.isoOfRangeEq_hom_fac _ _ _
      have hUb : Nonempty (FinAffineCover Ub.toScheme) := ⟨(Classical.choice hWV₂_cov).pullbackIso eWV₂⟩
      have hVb : Nonempty (FinAffineCover Vb.toScheme) := ⟨(Classical.choice hV₁₂_cov).pullbackIso eV₁₂⟩
      have hUbVb_cov : Nonempty (FinAffineCover (Ub ⊓ Vb).toScheme) :=
        ⟨(Classical.choice hWV₁₂_cov).pullbackIso eWV₁₂⟩
      let iso1 := H_dR_support_iso (sX₁ := O.ι ≫ sX) (sX₂ := O.ι ≫ sX)
        (sU₁ := Ub.ι ≫ O.ι ≫ sX) (sU₂ := (W ⊓ V₂).ι ≫ sX)
        (j₁ := Ub.ι) (j₂ := X.homOfLE (inf_le_inf_right V₂ (le_sup_left : W ≤ W')))
        rfl (by rw [← Category.assoc, Scheme.homOfLE_ι])
        (Iso.refl O.toScheme) eWV₂ (Category.id_comp _)
        (by rw [← Category.assoc, preimageOpensIsoOfLE_hom_fac, Category.assoc])
        (by simp only [Iso.refl_hom, Category.comp_id]; exact preimageOpensIsoOfLE_hom_homOfLE _)
        hW'V₂_cov hW'V₂_cov hUb hWV₂_cov (n - 1)
      let iso2 := H_dR_support_excision (O.ι ≫ sX) hUbVb hW'V₂_cov hUb hVb hUbVb_cov (n - 1)
      let iso3 := H_dR_support_iso (sX₁ := Vb.ι ≫ O.ι ≫ sX) (sX₂ := (V₁ ⊓ V₂).ι ≫ sX)
        (sU₁ := (Ub ⊓ Vb).ι ≫ O.ι ≫ sX) (sU₂ := (W ⊓ (V₁ ⊓ V₂)).ι ≫ sX)
        (j₁ := O.toScheme.homOfLE (inf_le_right : Ub ⊓ Vb ≤ Vb))
        (j₂ := X.homOfLE (inf_le_right : W ⊓ (V₁ ⊓ V₂) ≤ V₁ ⊓ V₂))
        (by rw [← Category.assoc, Scheme.homOfLE_ι]) (by rw [← Category.assoc, Scheme.homOfLE_ι])
        eV₁₂ eWV₁₂ (by rw [← Category.assoc, preimageOpensIsoOfLE_hom_fac, Category.assoc])
        (by rw [← Category.assoc, heWV₁₂_fac, Category.assoc])
        (by rw [← cancel_mono (V₁ ⊓ V₂).ι, Category.assoc, Category.assoc, Scheme.homOfLE_ι,
            preimageOpensIsoOfLE_hom_fac, heWV₁₂_fac, ← Category.assoc, Scheme.homOfLE_ι])
        hVb hV₁₂_cov hUbVb_cov hWV₁₂_cov (n - 1)
      exact @Equiv.subsingleton _ _ (iso1.trans (iso2.trans iso3.symm)).toEquiv (h12 hV₁₂_cov hWV₁₂_cov)
    have hV₂_W' : Subsingleton (H_dR_support (j := X.homOfLE (inf_le_right : W' ⊓ V₂ ≤ V₂))
        (sX := V₂.ι ≫ sX) (by rw [← Category.assoc, Scheme.homOfLE_ι]) hV₂ hW'V₂_cov n) := by
      have hstrat := H_dR_support_vanish_left_of_strat
        (j := X.homOfLE (inf_le_right : W' ⊓ V₂ ≤ V₂))
        (i := X.homOfLE (inf_le_inf_right V₂ (le_sup_left : W ≤ W')))
        (sX := V₂.ι ≫ sX) (sU := (W' ⊓ V₂).ι ≫ sX) (sW := (W ⊓ V₂).ι ≫ sX)
        (by rw [← Category.assoc, Scheme.homOfLE_ι])
        (by rw [← Category.assoc, Scheme.homOfLE_ι])
        hV₂ hW'V₂_cov hWV₂_cov n
      have hcomp_eq : X.homOfLE (inf_le_inf_right V₂ (le_sup_left : W ≤ W')) ≫
          X.homOfLE (inf_le_right : W' ⊓ V₂ ≤ V₂) = X.homOfLE (inf_le_right : W ⊓ V₂ ≤ V₂) := by
        rw [← cancel_mono V₂.ι, Category.assoc, Scheme.homOfLE_ι, Scheme.homOfLE_ι, Scheme.homOfLE_ι]
      have h2' : Subsingleton (H_dR_support
          (j := X.homOfLE (inf_le_inf_right V₂ (le_sup_left : W ≤ W')) ≫
            X.homOfLE (inf_le_right : W' ⊓ V₂ ≤ V₂))
          (sX := V₂.ι ≫ sX) (by rw [hcomp_eq, ← Category.assoc, Scheme.homOfLE_ι])
          hV₂ hWV₂_cov n) := by
        have haux : ∀ (f : (W ⊓ V₂).toScheme ⟶ V₂.toScheme)
            (hf : f = X.homOfLE (inf_le_right : W ⊓ V₂ ≤ V₂))
            (hfs : f ≫ V₂.ι ≫ sX = (W ⊓ V₂).ι ≫ sX),
            Subsingleton (H_dR_support hfs hV₂ hWV₂_cov n) := by
          intro f hf hfs; subst hf; exact h2 hWV₂_cov
        exact haux _ hcomp_eq _
      exact hstrat h2' hmid
    exact @Equiv.subsingleton _ _ isoExc.toEquiv hV₂_W'
  -- 3. Combine `H^n(X, W') = 0` and `H^n(W', W) = 0` via `H_dR_support_vanish_of_strat`!
  have hstrat := H_dR_support_vanish_of_strat
    (j := W'.ι) (i := X.homOfLE (le_sup_left : W ≤ W'))
    (sX := sX) (sU := W'.ι ≫ sX) (sW := W.ι ≫ sX)
    rfl (by rw [← Category.assoc, Scheme.homOfLE_ι]) hX hW' hW n hX_W' hW'_W
  have hcomp_eq : X.homOfLE (le_sup_left : W ≤ W') ≫ W'.ι = W.ι := Scheme.homOfLE_ι X _
  have haux : ∀ (f : W.toScheme ⟶ X) (hf : f = W.ι) (hfs : f ≫ sX = W.ι ≫ sX),
      Subsingleton (H_dR_support hfs hX hW n) →
      Subsingleton (H_dR_support (j := W.ι) (sX := sX) rfl hX hW n) := by
    intro f hf hfs hs; subst hf; exact hs
  exact haux _ hcomp_eq _ hstrat

/-- **Local-to-Global Supported Cohomology Vanishing (General Finite Open Cover):**
If `W ⊔ ⨆ i : Fin m, V i = ⊤` on a separated `K`-scheme `X`, and supported cohomology vanishes
below degree `N` on every nonempty finite intersection `s.inf V`, then `H^n_{X \ W}(X) = 0`
for all `n < N`! -/
theorem H_dR_support_vanish_of_cover {X : Scheme.{u}} [X.IsSeparated]
    (sX : X ⟶ Spec (CommRingCat.of K)) {W : X.Opens} {m : ℕ} (V : Fin m → X.Opens)
    (hcov : W ⊔ ⨆ i, V i = ⊤)
    (hX : Nonempty (FinAffineCover X)) (hW : Nonempty (FinAffineCover W.toScheme))
    (hV : ∀ i, Nonempty (FinAffineCover (V i).toScheme)) (N : ℤ)
    (hloc : ∀ (s : Finset (Fin m)), s.Nonempty →
      let O := s.inf V
      ∀ (hO : Nonempty (FinAffineCover O.toScheme))
        (hWO : Nonempty (FinAffineCover (W ⊓ O).toScheme)) (n : ℤ), n < N →
        Subsingleton (H_dR_support (j := X.homOfLE (inf_le_right : W ⊓ O ≤ O))
          (sX := O.ι ≫ sX) (by rw [← Category.assoc, Scheme.homOfLE_ι]) hO hWO n))
    (n : ℤ) (hn : n < N) :
    Subsingleton (H_dR_support (j := W.ι) (sX := sX) rfl hX hW n) := by
  -- Induct on `m` with ambient open `A : X.Opens`!
  suffices hgen : ∀ (k : ℕ) (A : X.Opens) (hA : Nonempty (FinAffineCover A.toScheme))
      (U : Fin k → X.Opens) (hU : ∀ i, Nonempty (FinAffineCover (U i).toScheme))
      (hAcov : A ≤ W ⊔ ⨆ i, U i),
      (∀ (s : Finset (Fin k)), s.Nonempty →
        let O := A ⊓ s.inf U
        ∀ (hO : Nonempty (FinAffineCover O.toScheme))
          (hWO : Nonempty (FinAffineCover (W ⊓ O).toScheme)) (d : ℤ), d < N →
          Subsingleton (H_dR_support (j := X.homOfLE (inf_le_right : W ⊓ O ≤ O))
            (sX := O.ι ≫ sX) (by rw [← Category.assoc, Scheme.homOfLE_ι]) hO hWO d)) →
      ∀ (hWA : Nonempty (FinAffineCover (W ⊓ A).toScheme)) (d : ℤ), d < N →
        Subsingleton (H_dR_support (j := X.homOfLE (inf_le_right : W ⊓ A ≤ A))
          (sX := A.ι ≫ sX) (by rw [← Category.assoc, Scheme.homOfLE_ι]) hA hWA d) by
    have htop_cov : Nonempty (FinAffineCover (⊤ : X.Opens).toScheme) := by
      let eTop : (⊤ : X.Opens).toScheme ≅ X :=
        IsOpenImmersion.isoOfRangeEq (⊤ : X.Opens).ι (𝟙 X) (by
          rw [← Scheme.Hom.coe_opensRange, Scheme.Opens.opensRange_ι,
              ← Scheme.Hom.coe_opensRange, Scheme.Hom.opensRange_of_isIso])
      exact ⟨(Classical.choice hX).pullbackIso eTop⟩
    have hWtop_cov : Nonempty (FinAffineCover (W ⊓ ⊤).toScheme) := by
      rw [inf_top_eq]; exact hW
    have hres := hgen m ⊤ htop_cov V hV (by rw [hcov]) (fun s hs hO hWO d hd => by
      let O := ⊤ ⊓ s.inf V
      have hOeq : O = s.inf V := top_inf_eq _
      have haux : ∀ (O' : X.Opens) (hEq : O' = s.inf V)
          (hO' : Nonempty (FinAffineCover O'.toScheme))
          (hWO' : Nonempty (FinAffineCover (W ⊓ O').toScheme)),
          Subsingleton (H_dR_support (j := X.homOfLE (inf_le_right : W ⊓ O' ≤ O'))
            (sX := O'.ι ≫ sX) (by rw [← Category.assoc, Scheme.homOfLE_ι]) hO' hWO' d) := by
        intro O' hEq hO' hWO'; subst hEq; exact hloc s hs hO' hWO' d hd
      exact haux O hOeq hO hWO) hWtop_cov n hn
    let eTop : (⊤ : X.Opens).toScheme ≅ X :=
      IsOpenImmersion.isoOfRangeEq (⊤ : X.Opens).ι (𝟙 X) (by
        rw [← Scheme.Hom.coe_opensRange, Scheme.Opens.opensRange_ι,
            ← Scheme.Hom.coe_opensRange, Scheme.Hom.opensRange_of_isIso])
    let eWTop : (W ⊓ ⊤).toScheme ≅ W.toScheme :=
      IsOpenImmersion.isoOfRangeEq (W ⊓ ⊤).ι W.ι (by simp)
    have htop_hom : eTop.hom = (⊤ : X.Opens).ι := by
      simpa using IsOpenImmersion.isoOfRangeEq_hom_fac (⊤ : X.Opens).ι (𝟙 X) (by
        rw [← Scheme.Hom.coe_opensRange, Scheme.Opens.opensRange_ι,
            ← Scheme.Hom.coe_opensRange, Scheme.Hom.opensRange_of_isIso])
    let iso := H_dR_support_iso (sX₁ := (⊤ : X.Opens).ι ≫ sX) (sX₂ := sX)
      (sU₁ := (W ⊓ ⊤).ι ≫ sX) (sU₂ := W.ι ≫ sX)
      (j₁ := X.homOfLE (inf_le_right : W ⊓ ⊤ ≤ ⊤)) (j₂ := W.ι)
      (by rw [← Category.assoc, Scheme.homOfLE_ι]) rfl
      eTop eWTop (by rw [htop_hom])
      (by rw [← Category.assoc, IsOpenImmersion.isoOfRangeEq_hom_fac])
      (by rw [htop_hom, IsOpenImmersion.isoOfRangeEq_hom_fac, Scheme.homOfLE_ι])
      htop_cov hX hWtop_cov hW n
    exact @Equiv.subsingleton _ _ iso.toEquiv hres
  intro k
  induction k with
  | zero =>
    intro A hA U _ hAcov _ hWA d _
    have hAW : A ≤ W := by
      have hbot : (⨆ i : Fin 0, U i) = ⊥ := by
        refine SetLike.ext fun x => ?_
        simp only [Opens.mem_iSup]
        exact ⟨fun ⟨i, _⟩ => Fin.elim0 i, False.elim⟩
      rwa [hbot, sup_bot_eq] at hAcov
    have : IsIso (X.homOfLE (inf_le_right : W ⊓ A ≤ A)) := by
      rw [isIso_iff_isOpenImmersion_and_surjective]
      refine ⟨inferInstance, ⟨fun x => ⟨⟨x.1, ⟨hAW x.2, x.2⟩⟩, ?_⟩⟩⟩
      exact Subtype.ext (congrArg
        (fun f : (W ⊓ A).toScheme ⟶ X => f.base ⟨x.1, ⟨hAW x.2, x.2⟩⟩)
        (Scheme.homOfLE_ι X (inf_le_right : W ⊓ A ≤ A)))
    exact H_dR_support_vanish_of_isIso _ hA hWA d
  | succ k ih =>
    intro A hA U hU hAcov hlocA hWA d hd
    let U₁ := A ⊓ U (Fin.last k)
    let U₂ := A ⊓ ⨆ i : Fin k, U i.castSucc
    have hU₁ : Nonempty (FinAffineCover U₁.toScheme) :=
      ⟨(Classical.choice hA).interOpens (Classical.choice (hU (Fin.last k)))⟩
    have hU₂ : Nonempty (FinAffineCover U₂.toScheme) := by
      have hfam : ∀ n (F : Fin n → X.Opens),
          (∀ i, Nonempty (FinAffineCover (F i).toScheme)) →
          Nonempty (FinAffineCover (⨆ i, F i).toScheme) := by
        intro n; induction n with
        | zero =>
          intro F _
          have hbot : (⨆ i : Fin 0, F i) = ⊥ := by
            refine SetLike.ext fun x => ?_
            simp only [Opens.mem_iSup]
            exact ⟨fun ⟨i, _⟩ => Fin.elim0 i, False.elim⟩
          exact ⟨{
            m := 0
            open_ := Fin.elim0
            isAffine := fun i => Fin.elim0 i
            covers := by
              apply Opens.ext; ext x
              have hfx : x.1 ∈ (⊥ : X.Opens) := hbot ▸ x.2
              exact False.elim hfx }⟩
        | succ n ihn =>
          intro F hF
          have hrest := ihn (fun i => F i.castSucc) (fun i => hF i.castSucc)
          have hsp : (⨆ i : Fin n, F i.castSucc) ⊔ F (Fin.last n) = ⨆ i, F i := by
            refine SetLike.ext fun x => ?_
            simp only [Opens.mem_sup, Opens.mem_iSup]
            exact ⟨fun h => h.elim (fun ⟨i, hi⟩ => ⟨i.castSucc, hi⟩) (fun hl => ⟨Fin.last n, hl⟩),
              fun ⟨j, hj⟩ => by
                revert hj
                exact Fin.lastCases (fun hj => Or.inr hj) (fun i hj => Or.inl ⟨i, hj⟩) j⟩
          have hsum : Nonempty (FinAffineCover ((⨆ i : Fin n, F i.castSucc) ⊔ F (Fin.last n)).toScheme) :=
            ⟨(Classical.choice hrest).sumOpens (Classical.choice (hF (Fin.last n)))⟩
          rwa [← hsp]
      exact ⟨(Classical.choice hA).interOpens (Classical.choice (hfam k (fun i => U i.castSucc)
        (fun i => hU i.castSucc)))⟩
    -- Transfer to Mayer–Vietoris inside `A.toScheme`!
    let Wa : A.toScheme.Opens := A.ι ⁻¹ᵁ (W ⊓ A)
    let V1a : A.toScheme.Opens := A.ι ⁻¹ᵁ U₁
    let V2a : A.toScheme.Opens := A.ι ⁻¹ᵁ U₂
    have hcovA : Wa ⊔ V1a ⊔ V2a = ⊤ := by
      apply Opens.ext; ext x
      change ((x.1 ∈ W ∧ x.1 ∈ A) ∨ (x.1 ∈ A ∧ x.1 ∈ U (Fin.last k))) ∨
        (x.1 ∈ A ∧ x.1 ∈ ⨆ i : Fin k, U i.castSucc) ↔ True
      refine ⟨fun _ => trivial, fun _ => ?_⟩
      have hx := hAcov x.2
      rcases hx with hw | hu
      · exact Or.inl (Or.inl ⟨hw, x.2⟩)
      · change x.1 ∈ ⨆ i, U i at hu
        rw [Opens.mem_iSup] at hu; obtain ⟨j, hj⟩ := hu
        revert hj
        exact Fin.lastCases (fun hj => Or.inl (Or.inr ⟨x.2, hj⟩))
          (fun i hj => Or.inr ⟨x.2, Opens.mem_iSup.mpr ⟨i, hj⟩⟩) j
    let eWA := preimageOpensIsoOfLE (inf_le_right : W ⊓ A ≤ A)
    let eU₁ := preimageOpensIsoOfLE (inf_le_left : U₁ ≤ A)
    let eU₂ := preimageOpensIsoOfLE (inf_le_left : U₂ ≤ A)
    have hWa_cov : Nonempty (FinAffineCover Wa.toScheme) := ⟨(Classical.choice hWA).pullbackIso eWA⟩
    have hV1a_cov : Nonempty (FinAffineCover V1a.toScheme) := ⟨(Classical.choice hU₁).pullbackIso eU₁⟩
    have hV2a_cov : Nonempty (FinAffineCover V2a.toScheme) := ⟨(Classical.choice hU₂).pullbackIso eU₂⟩
    -- Helper: transfer vanishing from ambient `B ≤ A` (`W ⊓ B ≤ B`) to `A.toScheme` (`Wa ⊓ A.ι ⁻¹ᵁ B ≤ A.ι ⁻¹ᵁ B`)!
    have htrans_A : ∀ (B : X.Opens) (hBA : B ≤ A)
        (hB : Nonempty (FinAffineCover B.toScheme))
        (hBa : Nonempty (FinAffineCover (A.ι ⁻¹ᵁ B).toScheme))
        (hWBa : Nonempty (FinAffineCover (Wa ⊓ A.ι ⁻¹ᵁ B).toScheme)) (deg : ℤ),
        (∀ hWB : Nonempty (FinAffineCover (W ⊓ B).toScheme),
          Subsingleton (H_dR_support (j := X.homOfLE (inf_le_right : W ⊓ B ≤ B))
            (sX := B.ι ≫ sX) (by rw [← Category.assoc, Scheme.homOfLE_ι]) hB hWB deg)) →
        Subsingleton (H_dR_support (j := A.toScheme.homOfLE (inf_le_right : Wa ⊓ A.ι ⁻¹ᵁ B ≤ A.ι ⁻¹ᵁ B))
          (sX := (A.ι ⁻¹ᵁ B).ι ≫ A.ι ≫ sX) (by rw [← Category.assoc, Scheme.homOfLE_ι])
          hBa hWBa deg) := by
      intro B hBA hB hBa hWBa deg hvan
      have hWB : Nonempty (FinAffineCover (W ⊓ B).toScheme) :=
        ⟨(Classical.choice hW).interOpens (Classical.choice hB)⟩
      let eB := preimageOpensIsoOfLE hBA
      have hcapB : (W ⊓ A) ⊓ B = W ⊓ B := by
        apply Opens.ext; ext x; change (x ∈ W ∧ x ∈ A) ∧ x ∈ B ↔ x ∈ W ∧ x ∈ B
        exact ⟨fun ⟨⟨hw, _⟩, hb⟩ => ⟨hw, hb⟩, fun ⟨hw, hb⟩ => ⟨⟨hw, hBA hb⟩, hb⟩⟩
      let eWB : (Wa ⊓ A.ι ⁻¹ᵁ B).toScheme ≅ (W ⊓ B).toScheme :=
        IsOpenImmersion.isoOfRangeEq ((Wa ⊓ A.ι ⁻¹ᵁ B).ι ≫ A.ι) (W ⊓ B).ι (by
          have hrange : ((Wa ⊓ A.ι ⁻¹ᵁ B).ι ≫ A.ι).opensRange = (W ⊓ B).ι.opensRange := by
            rw [Scheme.Hom.opensRange_comp, Scheme.Opens.opensRange_ι]
            have hpre : Wa ⊓ A.ι ⁻¹ᵁ B = A.ι ⁻¹ᵁ ((W ⊓ A) ⊓ B) := rfl
            rw [hpre, hcapB, Scheme.Hom.image_preimage_eq_opensRange_inf,
                Scheme.Opens.opensRange_ι, Scheme.Opens.opensRange_ι,
                inf_eq_right.mpr (inf_le_right.trans hBA)]
          exact (Scheme.Hom.coe_opensRange _).symm.trans
            ((congrArg (fun S : X.Opens => (S : Set X)) hrange).trans (Scheme.Hom.coe_opensRange _)))
      let isoB := H_dR_support_iso (sX₁ := (A.ι ⁻¹ᵁ B).ι ≫ A.ι ≫ sX) (sX₂ := B.ι ≫ sX)
        (sU₁ := (Wa ⊓ A.ι ⁻¹ᵁ B).ι ≫ A.ι ≫ sX) (sU₂ := (W ⊓ B).ι ≫ sX)
        (j₁ := A.toScheme.homOfLE (inf_le_right : Wa ⊓ A.ι ⁻¹ᵁ B ≤ A.ι ⁻¹ᵁ B))
        (j₂ := X.homOfLE (inf_le_right : W ⊓ B ≤ B))
        (by rw [← Category.assoc, Scheme.homOfLE_ι]) (by rw [← Category.assoc, Scheme.homOfLE_ι])
        eB eWB (by rw [← Category.assoc, preimageOpensIsoOfLE_hom_fac, Category.assoc])
        (by rw [← Category.assoc, IsOpenImmersion.isoOfRangeEq_hom_fac, Category.assoc])
        (by rw [← cancel_mono B.ι, Category.assoc, Category.assoc, Scheme.homOfLE_ι,
            preimageOpensIsoOfLE_hom_fac, IsOpenImmersion.isoOfRangeEq_hom_fac,
            ← Category.assoc, Scheme.homOfLE_ι]) hBa hB hWBa hWB deg
      exact @Equiv.subsingleton _ _ isoB.symm.toEquiv (hvan hWB)
    have hMV := H_dR_support_mayer_vietoris_vanish (A.ι ≫ sX) hcovA hA hWa_cov hV1a_cov hV2a_cov d
      (fun hWV1a => htrans_A U₁ inf_le_left hU₁ hV1a_cov hWV1a d fun hWU₁ => by
        have heq1 : U₁ = A ⊓ ({Fin.last k} : Finset (Fin (k + 1))).inf U := by simp [U₁]
        have haux : ∀ (O' : X.Opens) (hEq : O' = A ⊓ ({Fin.last k} : Finset (Fin (k + 1))).inf U)
            (hO' : Nonempty (FinAffineCover O'.toScheme))
            (hWO' : Nonempty (FinAffineCover (W ⊓ O').toScheme)),
            Subsingleton (H_dR_support (j := X.homOfLE (inf_le_right : W ⊓ O' ≤ O'))
              (sX := O'.ι ≫ sX) (by rw [← Category.assoc, Scheme.homOfLE_ι]) hO' hWO' d) := by
          intro O' hEq hO' hWO'; subst hEq
          exact hlocA {Fin.last k} (Finset.singleton_nonempty _) hO' hWO' d hd
        exact haux U₁ heq1 hU₁ hWU₁)
      (fun hWV2a => htrans_A U₂ inf_le_left hU₂ hV2a_cov hWV2a d fun hWU₂ =>
        ih U₂ hU₂ (fun i => U i.castSucc) (fun i => hU i.castSucc)
          (inf_le_right.trans le_sup_right)
          (fun s hs hO hWO deg hdeg => by
            let O := U₂ ⊓ s.inf (fun i => U i.castSucc)
            have hOeq : O = A ⊓ (s.map Fin.castSuccEmb).inf U := by
              obtain ⟨i₀, hi₀⟩ := hs
              apply Opens.ext; ext x
              change (x ∈ A ∧ x ∈ ⨆ i : Fin k, U i.castSucc) ∧ x ∈ s.inf (fun i => U i.castSucc) ↔
                x ∈ A ∧ x ∈ (s.map Fin.castSuccEmb).inf U
              have hinf_eq : (s.map Fin.castSuccEmb).inf U = s.inf (fun i => U i.castSucc) := by
                simp [Finset.inf_map]; rfl
              rw [hinf_eq]
              refine ⟨fun ⟨⟨ha, _⟩, hsx⟩ => ⟨ha, hsx⟩, fun ⟨ha, hsx⟩ => ⟨⟨ha, ?_⟩, hsx⟩⟩
              exact Opens.mem_iSup.mpr ⟨i₀, (Finset.inf_le hi₀ : s.inf (fun i => U i.castSucc) ≤ U i₀.castSucc) hsx⟩
            have haux : ∀ (O' : X.Opens) (hEq : O' = A ⊓ (s.map Fin.castSuccEmb).inf U)
                (hO' : Nonempty (FinAffineCover O'.toScheme))
                (hWO' : Nonempty (FinAffineCover (W ⊓ O').toScheme)),
                Subsingleton (H_dR_support (j := X.homOfLE (inf_le_right : W ⊓ O' ≤ O'))
                  (sX := O'.ι ≫ sX) (by rw [← Category.assoc, Scheme.homOfLE_ι]) hO' hWO' deg) := by
              intro O' hEq hO' hWO'; subst hEq
              exact hlocA (s.map Fin.castSuccEmb) (Finset.Nonempty.map hs) hO' hWO' deg hdeg
            exact haux O hOeq hO hWO)
          hWU₂ d hd)
      (fun hV12a hWV12a => by
        have hU₁₂_cov : Nonempty (FinAffineCover (U₁ ⊓ U₂).toScheme) :=
          ⟨(Classical.choice hU₁).interOpens (Classical.choice hU₂)⟩
        have hpre12 : V1a ⊓ V2a = A.ι ⁻¹ᵁ (U₁ ⊓ U₂) := rfl
        have hvan12 : ∀ hWU₁₂ : Nonempty (FinAffineCover (W ⊓ (U₁ ⊓ U₂)).toScheme),
            Subsingleton (H_dR_support (j := X.homOfLE (inf_le_right : W ⊓ (U₁ ⊓ U₂) ≤ U₁ ⊓ U₂))
              (sX := (U₁ ⊓ U₂).ι ≫ sX) (by rw [← Category.assoc, Scheme.homOfLE_ι])
              hU₁₂_cov hWU₁₂ (d - 1)) := fun hWU₁₂ =>
          ih (U₁ ⊓ U₂) hU₁₂_cov (fun i => U i.castSucc) (fun i => hU i.castSucc)
            (inf_le_right.trans (inf_le_right.trans le_sup_right))
            (fun s hs hO hWO deg hdeg => by
              let O := (U₁ ⊓ U₂) ⊓ s.inf (fun i => U i.castSucc)
              have hOeq : O = A ⊓ (insert (Fin.last k) (s.map Fin.castSuccEmb)).inf U := by
                obtain ⟨i₀, hi₀⟩ := hs
                apply Opens.ext; ext x
                have hinf_eq : (insert (Fin.last k) (s.map Fin.castSuccEmb)).inf U =
                    U (Fin.last k) ⊓ s.inf (fun i => U i.castSucc) := by
                  rw [Finset.inf_insert, Finset.inf_map]; rfl
                rw [hinf_eq]
                change ((x ∈ A ∧ x ∈ U (Fin.last k)) ∧ (x ∈ A ∧ x ∈ ⨆ i : Fin k, U i.castSucc)) ∧
                    x ∈ s.inf (fun i => U i.castSucc) ↔
                  x ∈ A ∧ (x ∈ U (Fin.last k) ∧ x ∈ s.inf (fun i => U i.castSucc))
                refine ⟨fun ⟨⟨⟨ha, hl⟩, _⟩, hsx⟩ => ⟨ha, hl, hsx⟩,
                  fun ⟨ha, hl, hsx⟩ => ⟨⟨⟨ha, hl⟩, ⟨ha, ?_⟩⟩, hsx⟩⟩
                exact Opens.mem_iSup.mpr ⟨i₀, (Finset.inf_le hi₀ :
                  s.inf (fun i => U i.castSucc) ≤ U i₀.castSucc) hsx⟩
              have haux : ∀ (O' : X.Opens)
                  (hEq : O' = A ⊓ (insert (Fin.last k) (s.map Fin.castSuccEmb)).inf U)
                  (hO' : Nonempty (FinAffineCover O'.toScheme))
                  (hWO' : Nonempty (FinAffineCover (W ⊓ O').toScheme)),
                  Subsingleton (H_dR_support (j := X.homOfLE (inf_le_right : W ⊓ O' ≤ O'))
                    (sX := O'.ι ≫ sX) (by rw [← Category.assoc, Scheme.homOfLE_ι]) hO' hWO' deg) := by
                intro O' hEq hO' hWO'; subst hEq
                exact hlocA _ (Finset.insert_nonempty _ _) hO' hWO' deg hdeg
              exact haux O hOeq hO hWO)
            hWU₁₂ (d - 1) (by omega)
        exact htrans_A (U₁ ⊓ U₂) (inf_le_left.trans inf_le_left) hU₁₂_cov hV12a hWV12a (d - 1) hvan12)
    let isoA := H_dR_support_iso (sX₁ := A.ι ≫ sX) (sX₂ := A.ι ≫ sX)
      (sU₁ := Wa.ι ≫ A.ι ≫ sX) (sU₂ := (W ⊓ A).ι ≫ sX)
      (j₁ := Wa.ι) (j₂ := X.homOfLE (inf_le_right : W ⊓ A ≤ A))
      rfl (by rw [← Category.assoc, Scheme.homOfLE_ι])
      (Iso.refl A.toScheme) eWA (Category.id_comp _)
      (by rw [← Category.assoc, preimageOpensIsoOfLE_hom_fac, Category.assoc])
      (by simp only [Iso.refl_hom, Category.comp_id]; exact preimageOpensIsoOfLE_hom_homOfLE _)
      hA hA hWa_cov hWA d
    exact @Equiv.subsingleton _ _ isoA.toEquiv hMV

/-- **Local-to-Global Supported Cohomology Vanishing (Affine Open Cover of the Support):**
If `W ⊔ ⨆ i : Fin m, V i = ⊤` on a separated `K`-scheme `X` with each `V i` affine, and
supported cohomology vanishes below degree `N` on every affine open `O ≤ V i` (for some `i`),
then `H^n_{X \ W}(X) = 0` for all `n < N`! -/
theorem H_dR_support_vanish_of_affine_cover {X : Scheme.{u}} [X.IsSeparated]
    (sX : X ⟶ Spec (CommRingCat.of K)) {W : X.Opens} {m : ℕ} (V : Fin m → X.Opens)
    (hVaff : ∀ i, IsAffineOpen (V i)) (hcov : W ⊔ ⨆ i, V i = ⊤)
    (hX : Nonempty (FinAffineCover X)) (hW : Nonempty (FinAffineCover W.toScheme)) (N : ℤ)
    (hloc : ∀ (O : X.Opens) (hOaff : IsAffineOpen O) (_ : ∃ i, O ≤ V i)
        (hO : Nonempty (FinAffineCover O.toScheme))
        (hWO : Nonempty (FinAffineCover (W ⊓ O).toScheme)) (n : ℤ), n < N →
        Subsingleton (H_dR_support (j := X.homOfLE (inf_le_right : W ⊓ O ≤ O))
          (sX := O.ι ≫ sX) (by rw [← Category.assoc, Scheme.homOfLE_ι]) hO hWO n))
    (n : ℤ) (hn : n < N) :
    Subsingleton (H_dR_support (j := W.ι) (sX := sX) rfl hX hW n) := by
  refine H_dR_support_vanish_of_cover sX V hcov hX hW
    (fun i => ⟨FinAffineCover.ofIsAffineOpen (hVaff i)⟩) N ?_ n hn
  intro s hs O hO hWO d hd
  have hOaff : IsAffineOpen (s.inf V) := by
    clear O hO hWO d hd
    induction s using Finset.induction_on with
    | empty => exact absurd hs Finset.not_nonempty_empty
    | insert a t hat iht =>
      by_cases ht : t.Nonempty
      · rw [Finset.inf_insert]
        exact (hVaff a).inf (iht ht)
      · rw [Finset.not_nonempty_iff_eq_empty] at ht; subst ht
        simpa using hVaff a
  obtain ⟨i₀, hi₀⟩ := hs
  exact hloc O hOaff ⟨i₀, Finset.inf_le hi₀⟩ hO hWO d hd

end SupportVanishProof

end HodgeComputer.CechDeRham

end

universe u

theorem solution : HodgeComputer.CechDeRham.SupportVanishBundle.{u} where
  H_dR_support_mayer_vietoris_vanish := fun {_} _ {_} _ sX {_ _ _} hcov hX hW hV₁ hV₂ n h1 h2 h12 =>
    HodgeComputer.CechDeRham.H_dR_support_mayer_vietoris_vanish sX hcov hX hW hV₁ hV₂ n h1 h2 h12
  H_dR_support_vanish_of_cover := fun {_} _ {_} _ sX {_ _} V hcov hX hW hV N hloc n hn =>
    HodgeComputer.CechDeRham.H_dR_support_vanish_of_cover sX V hcov hX hW hV N hloc n hn
  H_dR_support_vanish_of_affine_cover := fun {_} _ {_} _ sX {_ _} V hVaff hcov hX hW N hloc n hn =>
    HodgeComputer.CechDeRham.H_dR_support_vanish_of_affine_cover sX V hVaff hcov hX hW N hloc n hn
