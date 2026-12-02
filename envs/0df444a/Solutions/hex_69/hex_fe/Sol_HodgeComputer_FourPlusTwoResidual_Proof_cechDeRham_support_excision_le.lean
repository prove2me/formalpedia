-- Prove2me | solution 1 for HodgeComputer.FourPlusTwoResidual.Proof.cechDeRham_support_excision_le
-- status  : ACCEPTED   (prove)
-- author  : @benediamond
-- created : 2026-12-02T16:21:26.203276+00:00
-- url     : https://prove2.me/submissions/1fb1763e-3164-4724-aca5-e97b2d4f8398

import Definitions.hex_d2.hex_a3.Def_HodgeComputerFormal_CechDeRham_SupportExcisionHelpers

set_option autoImplicit false

noncomputable section

open CategoryTheory AlgebraicGeometry Opposite TopologicalSpace

namespace HodgeComputer.CechDeRham

universe u

section ExcisionLeProof

variable {K : Type u} [CommRing K]

lemma ExcisionCoverQuad.isQuasiIso_of_le_h23 {X : Scheme.{u}} [X.IsSeparated]
    (sX : X ⟶ Spec (CommRingCat.of K)) {U V V₁ : X.Opens} (hV₁V : V₁ ≤ V)
    (CovV_b : FinAffineCover V.toScheme) (CovUV_b : FinAffineCover (U ⊓ V).toScheme)
    (CovV₁_b : FinAffineCover V₁.toScheme) (CovUV₁ : FinAffineCover (U ⊓ V₁).toScheme)
    (ρV_XV : Fin CovUV_b.m → Fin CovV_b.m)
    (hρV_XV : ∀ s, CovUV_b.open_ s ≤ (X.homOfLE (inf_le_right : U ⊓ V ≤ V)) ⁻¹ᵁ CovV_b.open_ (ρV_XV s))
    (ρV₁ : Fin CovUV₁.m → Fin CovV₁_b.m)
    (hρV₁ : ∀ i, CovUV₁.open_ i ≤ (X.homOfLE (inf_le_right : U ⊓ V₁ ≤ V₁)) ⁻¹ᵁ CovV₁_b.open_ (ρV₁ i))
    (πV₁_V : Fin CovV₁_b.m → Fin CovV_b.m)
    (hπV₁_V : ∀ t, CovV₁_b.open_ t ≤ (X.homOfLE hV₁V) ⁻¹ᵁ CovV_b.open_ (πV₁_V t))
    (πUV₁_UV : Fin CovUV₁.m → Fin CovUV_b.m)
    (hπUV₁_UV : ∀ i, CovUV₁.open_ i ≤ (X.homOfLE (inf_le_inf_left U hV₁V)) ⁻¹ᵁ CovUV_b.open_ (πUV₁_UV i))
    (hidx : πV₁_V ∘ ρV₁ = ρV_XV ∘ πUV₁_UV)
    (hsq23 : (pullbackChainMap (f := X.homOfLE (inf_le_right : U ⊓ V₁ ≤ V₁)) (sY := V₁.ι ≫ sX)
        (by rw [← Category.assoc, Scheme.homOfLE_ι]) CovUV₁ CovV₁_b ρV₁ hρV₁).comp
      (pullbackChainMap (f := X.homOfLE hV₁V) (sY := V.ι ≫ sX)
        (by rw [← Category.assoc, Scheme.homOfLE_ι]) CovV₁_b CovV_b πV₁_V hπV₁_V) =
      (pullbackChainMap (f := X.homOfLE (inf_le_inf_left U hV₁V)) (sY := (U ⊓ V).ι ≫ sX)
        (by rw [← Category.assoc, Scheme.homOfLE_ι]) CovUV₁ CovUV_b πUV₁_UV hπUV₁_UV).comp
      (pullbackChainMap (f := X.homOfLE (inf_le_right : U ⊓ V ≤ V)) (sY := V.ι ≫ sX)
        (by rw [← Category.assoc, Scheme.homOfLE_ι]) CovUV_b CovV_b ρV_XV hρV_XV))
    (hQ₂ : ∀ Q₂ : ExcisionCoverQuad (V.ι ⁻¹ᵁ U) (V.ι ⁻¹ᵁ V₁), (Q₂.map (V.ι ≫ sX)).IsQuasiIso) :
    (KComplex.fibMap
      (pullbackChainMap (f := X.homOfLE hV₁V) (sY := V.ι ≫ sX)
        (by rw [← Category.assoc, Scheme.homOfLE_ι]) CovV₁_b CovV_b πV₁_V hπV₁_V)
      (pullbackChainMap (f := X.homOfLE (inf_le_inf_left U hV₁V)) (sY := (U ⊓ V).ι ≫ sX)
        (by rw [← Category.assoc, Scheme.homOfLE_ι]) CovUV₁ CovUV_b πUV₁_UV hπUV₁_UV)
      hsq23).IsQuasiIso := by
  let eV : V.toScheme ≅ V.toScheme := Iso.refl V.toScheme
  let eU_V := preimageOpensIso V U
  let eV₁ := preimageOpensIsoOfLE hV₁V
  let eUV₁ := preimageInfOpensIso U hV₁V
  have hj₁_sq : (V.ι ⁻¹ᵁ U).ι ≫ eV.hom = eU_V.hom ≫ X.homOfLE (inf_le_right : U ⊓ V ≤ V) := by
    simp only [eV, Iso.refl_hom, Category.comp_id]
    exact (preimageOpensIso_hom_homOfLE V U).symm
  have hj₂_sq : V.toScheme.homOfLE (inf_le_right : (V.ι ⁻¹ᵁ U) ⊓ (V.ι ⁻¹ᵁ V₁) ≤ V.ι ⁻¹ᵁ V₁) ≫
      eV₁.hom = eUV₁.hom ≫ X.homOfLE (inf_le_right : U ⊓ V₁ ≤ V₁) := by
    rw [← cancel_mono V₁.ι, Category.assoc, Category.assoc, preimageOpensIsoOfLE_hom_fac,
        Scheme.homOfLE_ι, preimageInfOpensIso_hom_fac, ← Category.assoc, Scheme.homOfLE_ι]
  have hfX_sq : (V.ι ⁻¹ᵁ V₁).ι ≫ eV.hom = eV₁.hom ≫ X.homOfLE hV₁V := by
    simp only [eV, Iso.refl_hom, Category.comp_id]
    exact (preimageOpensIsoOfLE_hom_homOfLE hV₁V).symm
  have hfU_sq : V.toScheme.homOfLE (inf_le_left : (V.ι ⁻¹ᵁ U) ⊓ (V.ι ⁻¹ᵁ V₁) ≤ V.ι ⁻¹ᵁ U) ≫
      eU_V.hom = eUV₁.hom ≫ X.homOfLE (inf_le_inf_left U hV₁V) := by
    rw [← cancel_mono (U ⊓ V).ι, Category.assoc, Category.assoc, preimageOpensIso_hom_fac,
        Scheme.homOfLE_ι, preimageInfOpensIso_hom_fac, ← Category.assoc, Scheme.homOfLE_ι]
  have hρ₁' : ∀ i, (CovUV_b.pullbackIso eU_V).open_ i ≤
      (V.ι ⁻¹ᵁ U).ι ⁻¹ᵁ (CovV_b.pullbackIso eV).open_ (ρV_XV i) := fun i x hx => by
    change eV.hom ((V.ι ⁻¹ᵁ U).ι x) ∈ CovV_b.open_ (ρV_XV i)
    rw [← Scheme.Hom.comp_apply, hj₁_sq, Scheme.Hom.comp_apply]
    exact hρV_XV i hx
  have hρ₂' : ∀ i, (CovUV₁.pullbackIso eUV₁).open_ i ≤
      (V.toScheme.homOfLE (inf_le_right : (V.ι ⁻¹ᵁ U) ⊓ (V.ι ⁻¹ᵁ V₁) ≤ V.ι ⁻¹ᵁ V₁)) ⁻¹ᵁ
        (CovV₁_b.pullbackIso eV₁).open_ (ρV₁ i) := fun i x hx => by
    change eV₁.hom (V.toScheme.homOfLE inf_le_right x) ∈ CovV₁_b.open_ (ρV₁ i)
    rw [← Scheme.Hom.comp_apply, hj₂_sq, Scheme.Hom.comp_apply]
    exact hρV₁ i hx
  have hπX' : ∀ i, (CovV₁_b.pullbackIso eV₁).open_ i ≤
      (V.ι ⁻¹ᵁ V₁).ι ⁻¹ᵁ (CovV_b.pullbackIso eV).open_ (πV₁_V i) := fun i x hx => by
    change eV.hom ((V.ι ⁻¹ᵁ V₁).ι x) ∈ CovV_b.open_ (πV₁_V i)
    rw [← Scheme.Hom.comp_apply, hfX_sq, Scheme.Hom.comp_apply]
    exact hπV₁_V i hx
  have hπU' : ∀ i, (CovUV₁.pullbackIso eUV₁).open_ i ≤
      (V.toScheme.homOfLE (inf_le_left : (V.ι ⁻¹ᵁ U) ⊓ (V.ι ⁻¹ᵁ V₁) ≤ V.ι ⁻¹ᵁ U)) ⁻¹ᵁ
        (CovUV_b.pullbackIso eU_V).open_ (πUV₁_UV i) := fun i x hx => by
    change eU_V.hom (V.toScheme.homOfLE inf_le_left x) ∈ CovUV_b.open_ (πUV₁_UV i)
    rw [← Scheme.Hom.comp_apply, hfU_sq, Scheme.Hom.comp_apply]
    exact hπUV₁_UV i hx
  let Q₂ : ExcisionCoverQuad (V.ι ⁻¹ᵁ U) (V.ι ⁻¹ᵁ V₁) :=
    { CovX := CovV_b.pullbackIso eV
      CovU := CovUV_b.pullbackIso eU_V
      CovV := CovV₁_b.pullbackIso eV₁
      CovUV := CovUV₁.pullbackIso eUV₁
      ρX := ρV_XV, hρX := hρ₁', ρV := ρV₁, hρV := hρ₂'
      πV := πV₁_V, hπV := hπX', πUV := πUV₁_UV, hπUV := hπU'
      hidx := hidx }
  rw [fibMap_isQuasiIso_iff_of_isos
    (sX₁ := V.ι ≫ sX) (sU₁ := (U ⊓ V).ι ≫ sX) (sX₂ := V₁.ι ≫ sX) (sU₂ := (U ⊓ V₁).ι ≫ sX)
    (sX₁' := V.ι ≫ sX) (sU₁' := (V.ι ⁻¹ᵁ U).ι ≫ V.ι ≫ sX)
    (sX₂' := (V.ι ⁻¹ᵁ V₁).ι ≫ V.ι ≫ sX) (sU₂' := ((V.ι ⁻¹ᵁ U) ⊓ (V.ι ⁻¹ᵁ V₁)).ι ≫ V.ι ≫ sX)
    (by rw [← Category.assoc, Scheme.homOfLE_ι]) (by rw [← Category.assoc, Scheme.homOfLE_ι])
    (by rw [← Category.assoc, Scheme.homOfLE_ι]) (by rw [← Category.assoc, Scheme.homOfLE_ι])
    (by rw [← cancel_mono V.ι, Category.assoc, Category.assoc, Scheme.homOfLE_ι, Scheme.homOfLE_ι,
        Scheme.homOfLE_ι, Scheme.homOfLE_ι])
    rfl (by rw [← Category.assoc, Scheme.homOfLE_ι]) rfl (by rw [← Category.assoc, Scheme.homOfLE_ι])
    (by simp only [Scheme.homOfLE_ι])
    eV eU_V eV₁ eUV₁ (Category.id_comp _)
    (by rw [← Category.assoc, preimageOpensIso_hom_fac, Category.assoc])
    (by rw [← Category.assoc, preimageOpensIsoOfLE_hom_fac, Category.assoc])
    (by rw [← Category.assoc, preimageInfOpensIso_hom_fac, Category.assoc])
    hj₁_sq hj₂_sq hfX_sq hfU_sq
    CovV_b CovUV_b CovV₁_b CovUV₁ ρV_XV hρV_XV ρV₁ hρV₁ πV₁_V hπV₁_V πUV₁_UV hπUV₁_UV
    hidx hρ₁' hρ₂' hπX' hπU']
  exact hQ₂ Q₂

lemma isQuasiIso_of_comp_eq_chainMap {A B C : KComplex.{u, u} K}
    {f : KChainMap A B} {g : KChainMap B C} {h : KChainMap A C}
    (hcomp : g.comp f = h) (hg : g.IsQuasiIso) (hh : h.IsQuasiIso) :
    f.IsQuasiIso := by
  intro n
  have hcoe : (g.mapH n : _ → _) ∘ (f.mapH n : _ → _) = (h.mapH n : _ → _) := by
    funext z
    change (g.mapH n ∘ₗ f.mapH n) z = h.mapH n z
    rw [← KChainMap.mapH_comp, hcomp]
  exact (Function.Bijective.of_comp_iff' (hg n) _).mp (hcoe.symm ▸ hh n)

lemma ExcisionCoverQuad.isQuasiIso_of_le_hcomp {X : Scheme.{u}}
    (sX : X ⟶ Spec (CommRingCat.of K)) {U V V₁ : X.Opens} (hV₁V : V₁ ≤ V)
    (CovX : FinAffineCover X) (CovU : FinAffineCover U.toScheme)
    (CovV : FinAffineCover V.toScheme) (CovUV : FinAffineCover (U ⊓ V).toScheme)
    (CovV₁ : FinAffineCover V₁.toScheme) (CovUV₁ : FinAffineCover (U ⊓ V₁).toScheme)
    (ρX : Fin CovU.m → Fin CovX.m) (hρX : ∀ i, CovU.open_ i ≤ U.ι ⁻¹ᵁ CovX.open_ (ρX i))
    (ρV : Fin CovUV.m → Fin CovV.m)
    (hρV : ∀ i, CovUV.open_ i ≤ (X.homOfLE (inf_le_right : U ⊓ V ≤ V)) ⁻¹ᵁ CovV.open_ (ρV i))
    (πV : Fin CovV.m → Fin CovX.m) (hπV : ∀ i, CovV.open_ i ≤ V.ι ⁻¹ᵁ CovX.open_ (πV i))
    (πUV : Fin CovUV.m → Fin CovU.m)
    (hπUV : ∀ i, CovUV.open_ i ≤ (X.homOfLE (inf_le_left : U ⊓ V ≤ U)) ⁻¹ᵁ CovU.open_ (πUV i))
    (hidx : πV ∘ ρV = ρX ∘ πUV)
    (ρV₁ : Fin CovUV₁.m → Fin CovV₁.m)
    (hρV₁ : ∀ i, CovUV₁.open_ i ≤ (X.homOfLE (inf_le_right : U ⊓ V₁ ≤ V₁)) ⁻¹ᵁ CovV₁.open_ (ρV₁ i))
    (πV₁_V : Fin CovV₁.m → Fin CovV.m)
    (hπV₁_V : ∀ t, CovV₁.open_ t ≤ (X.homOfLE hV₁V) ⁻¹ᵁ CovV.open_ (πV₁_V t))
    (πUV₁_UV : Fin CovUV₁.m → Fin CovUV.m)
    (hπUV₁_UV : ∀ i, CovUV₁.open_ i ≤ (X.homOfLE (inf_le_inf_left U hV₁V)) ⁻¹ᵁ CovUV.open_ (πUV₁_UV i))
    (hπV₁ : ∀ i, CovV₁.open_ i ≤ V₁.ι ⁻¹ᵁ CovX.open_ ((πV ∘ πV₁_V) i))
    (hπUV₁ : ∀ i, CovUV₁.open_ i ≤ (X.homOfLE (inf_le_left : U ⊓ V₁ ≤ U)) ⁻¹ᵁ CovU.open_ ((πUV ∘ πUV₁_UV) i))
    (hidx₁ : (πV ∘ πV₁_V) ∘ ρV₁ = ρX ∘ (πUV ∘ πUV₁_UV))
    (hsq23 : (pullbackChainMap (f := X.homOfLE (inf_le_right : U ⊓ V₁ ≤ V₁)) (sY := V₁.ι ≫ sX)
        (by rw [← Category.assoc, Scheme.homOfLE_ι]) CovUV₁ CovV₁ ρV₁ hρV₁).comp
      (pullbackChainMap (f := X.homOfLE hV₁V) (sY := V.ι ≫ sX)
        (by rw [← Category.assoc, Scheme.homOfLE_ι]) CovV₁ CovV πV₁_V hπV₁_V) =
      (pullbackChainMap (f := X.homOfLE (inf_le_inf_left U hV₁V)) (sY := (U ⊓ V).ι ≫ sX)
        (by rw [← Category.assoc, Scheme.homOfLE_ι]) CovUV₁ CovUV πUV₁_UV hπUV₁_UV).comp
      (pullbackChainMap (f := X.homOfLE (inf_le_right : U ⊓ V ≤ V)) (sY := V.ι ≫ sX)
        (by rw [← Category.assoc, Scheme.homOfLE_ι]) CovUV CovV ρV hρV))
    (hqis23 : (KComplex.fibMap
      (pullbackChainMap (f := X.homOfLE hV₁V) (sY := V.ι ≫ sX)
        (by rw [← Category.assoc, Scheme.homOfLE_ι]) CovV₁ CovV πV₁_V hπV₁_V)
      (pullbackChainMap (f := X.homOfLE (inf_le_inf_left U hV₁V)) (sY := (U ⊓ V).ι ≫ sX)
        (by rw [← Category.assoc, Scheme.homOfLE_ι]) CovUV₁ CovUV πUV₁_UV hπUV₁_UV)
      hsq23).IsQuasiIso)
    (hqis13 : ((ExcisionCoverQuad.mk (U := U) (V := V₁) CovX CovU CovV₁ CovUV₁
        ρX hρX ρV₁ hρV₁ (πV ∘ πV₁_V) hπV₁ (πUV ∘ πUV₁_UV) hπUV₁ hidx₁).map sX).IsQuasiIso) :
    ((ExcisionCoverQuad.mk (U := U) (V := V) CovX CovU CovV CovUV
        ρX hρX ρV hρV πV hπV πUV hπUV hidx).map sX).IsQuasiIso := by
  let Q_XV : ExcisionCoverQuad U V :=
    { CovX := CovX, CovU := CovU, CovV := CovV, CovUV := CovUV,
      ρX := ρX, hρX := hρX, ρV := ρV, hρV := hρV, πV := πV, hπV := hπV,
      πUV := πUV, hπUV := hπUV, hidx := hidx }
  let Q_XV₁ : ExcisionCoverQuad U V₁ :=
    { CovX := CovX, CovU := CovU, CovV := CovV₁, CovUV := CovUV₁,
      ρX := ρX, hρX := hρX, ρV := ρV₁, hρV := hρV₁, πV := πV ∘ πV₁_V, hπV := hπV₁,
      πUV := πUV ∘ πUV₁_UV, hπUV := hπUV₁, hidx := hidx₁ }
  let φ23 := KComplex.fibMap
    (pullbackChainMap (f := X.homOfLE hV₁V) (sY := V.ι ≫ sX)
      (by rw [← Category.assoc, Scheme.homOfLE_ι]) CovV₁ CovV πV₁_V hπV₁_V)
    (pullbackChainMap (f := X.homOfLE (inf_le_inf_left U hV₁V)) (sY := (U ⊓ V).ι ≫ sX)
      (by rw [← Category.assoc, Scheme.homOfLE_ι]) CovUV₁ CovUV πUV₁_UV hπUV₁_UV)
    hsq23
  have hcomp : φ23.comp (Q_XV.map sX) = Q_XV₁.map sX := by
    apply KChainMap.ext; intro d; refine LinearMap.ext fun p => Prod.ext ?_ ?_
    · have h1 := pullbackChainMap_comp
        (sX := V₁.ι ≫ sX) (sY := V.ι ≫ sX) (sZ := sX)
        (f := X.homOfLE hV₁V) (g := V.ι)
        (by rw [← Category.assoc, Scheme.homOfLE_ι]) rfl
        CovV₁ CovV CovX πV₁_V hπV₁_V πV hπV
      have hV1 : X.homOfLE hV₁V ≫ V.ι = V₁.ι := Scheme.homOfLE_ι X hV₁V
      have haux : ∀ (f : V₁.toScheme ⟶ X) (hf : f = V₁.ι) (hfs : f ≫ sX = V₁.ι ≫ sX)
          (hp : ∀ t, CovV₁.open_ t ≤ f ⁻¹ᵁ CovX.open_ ((πV ∘ πV₁_V) t)),
          (pullbackChainMap hfs CovV₁ CovX (πV ∘ πV₁_V) hp).f d p.1 =
          (pullbackChainMap (f := V₁.ι) (sY := sX) rfl CovV₁ CovX (πV ∘ πV₁_V) hπV₁).f d p.1 := by
        intro f hf hfs hp; subst hf; rfl
      exact (LinearMap.congr_fun (congrArg (fun φ => φ.f d) h1) p.1).trans (haux _ hV1 _ _)
    · have h2 := pullbackChainMap_comp
        (sX := (U ⊓ V₁).ι ≫ sX) (sY := (U ⊓ V).ι ≫ sX) (sZ := U.ι ≫ sX)
        (f := X.homOfLE (inf_le_inf_left U hV₁V))
        (g := X.homOfLE (inf_le_left : U ⊓ V ≤ U))
        (by rw [← Category.assoc, Scheme.homOfLE_ι]) (by rw [← Category.assoc, Scheme.homOfLE_ι])
        CovUV₁ CovUV CovU πUV₁_UV hπUV₁_UV πUV hπUV
      have hUV1 : X.homOfLE (inf_le_inf_left U hV₁V) ≫ X.homOfLE (inf_le_left : U ⊓ V ≤ U) =
          X.homOfLE (inf_le_left : U ⊓ V₁ ≤ U) := by
        rw [← cancel_mono U.ι, Category.assoc, Scheme.homOfLE_ι, Scheme.homOfLE_ι, Scheme.homOfLE_ι]
      have haux : ∀ (f : (U ⊓ V₁).toScheme ⟶ U.toScheme) (hf : f = X.homOfLE (inf_le_left : U ⊓ V₁ ≤ U))
          (hfs : f ≫ U.ι ≫ sX = (U ⊓ V₁).ι ≫ sX)
          (hp : ∀ i, CovUV₁.open_ i ≤ f ⁻¹ᵁ CovU.open_ ((πUV ∘ πUV₁_UV) i)),
          (pullbackChainMap hfs CovUV₁ CovU (πUV ∘ πUV₁_UV) hp).f (d - 1) p.2 =
          (pullbackChainMap (f := X.homOfLE (inf_le_left : U ⊓ V₁ ≤ U)) (sY := U.ι ≫ sX)
            (by rw [← Category.assoc, Scheme.homOfLE_ι]) CovUV₁ CovU (πUV ∘ πUV₁_UV) hπUV₁).f
            (d - 1) p.2 := by
        intro f hf hfs hp; subst hf; rfl
      exact (LinearMap.congr_fun (congrArg (fun φ => φ.f (d - 1)) h2) p.2).trans (haux _ hUV1 _ _)
  exact isQuasiIso_of_comp_eq_chainMap hcomp hqis23 hqis13

/-- **2-out-of-3 Restriction Principle for Excision:** If `V₁ ≤ V` with `U ⊔ V₁ = ⊤`, and excision
holds for `(X, U, V₁)` AND for `(V, V.ι ⁻¹ᵁ U, V.ι ⁻¹ᵁ V₁)`, then excision holds for `(X, U, V)`! -/
lemma ExcisionCoverQuad.isQuasiIso_of_le {X : Scheme.{u}} [X.IsSeparated]
    (sX : X ⟶ Spec (CommRingCat.of K)) {U V V₁ : X.Opens} (hV₁V : V₁ ≤ V) (hUV₁ : U ⊔ V₁ = ⊤)
    (CovV₁ : FinAffineCover V₁.toScheme)
    (hQ₁ : ∀ Q₁ : ExcisionCoverQuad U V₁, (Q₁.map sX).IsQuasiIso)
    (hQ₂ : ∀ Q₂ : ExcisionCoverQuad (V.ι ⁻¹ᵁ U) (V.ι ⁻¹ᵁ V₁), (Q₂.map (V.ι ≫ sX)).IsQuasiIso)
    (Q : ExcisionCoverQuad U V) : (Q.map sX).IsQuasiIso := by
  let CovU := Q.CovU
  let CovV := Q.CovV
  let CovUV₁ := CovU.interOpens CovV₁
  let CovUV := CovU.interOpens CovV
  let n0 := CovUV₁.m
  let n1 := CovUV.m
  let n2 := CovU.m
  let n3 := CovV₁.m
  let n4 := CovV.m
  let b0 := CovUV₁.toAmbient
  let b1 := CovUV.toAmbient
  let b2 := CovU.toAmbient
  let b3 := CovV₁.toAmbient
  let b4 := CovV.toAmbient
  let fUV : Fin (n0 + n1) → X.Opens := Fin.append b0 b1
  let fU : Fin ((n0 + n1) + n2) → X.Opens := Fin.append fUV b2
  let fV₁ : Fin (n0 + n3) → X.Opens := Fin.append b0 b3
  let fV : Fin (((n0 + n1) + n3) + n4) → X.Opens := Fin.append (Fin.append fUV b3) b4
  let fX : Fin ((((n0 + n1) + n2) + n3) + n4) → X.Opens := Fin.append (Fin.append fU b3) b4
  let CovUV_b : FinAffineCover (U ⊓ V).toScheme := FinAffineCover.ofOpensFamily fUV
    (fun t => by
      refine Fin.addCases (fun i => ?_) (fun j => ?_) t
      · simp only [fUV, Fin.append_left]; exact (CovUV₁.toAmbient_le i).trans (inf_le_inf_left U hV₁V)
      · simp only [fUV, Fin.append_right]; exact CovUV.toAmbient_le j)
    (fun t => by
      refine Fin.addCases (fun i => ?_) (fun j => ?_) t
      · simp only [fUV, Fin.append_left]; exact CovUV₁.toAmbient_isAffine i
      · simp only [fUV, Fin.append_right]; exact CovUV.toAmbient_isAffine j)
    (by
      apply Opens.ext; ext x
      change x ∈ ⨆ t, fUV t ↔ x ∈ U ⊓ V
      simp only [Opens.mem_iSup]
      constructor
      · rintro ⟨t, ht⟩
        revert ht
        refine Fin.addCases (fun i ht => ?_) (fun j ht => ?_) t
        · simp only [fUV, Fin.append_left] at ht; exact inf_le_inf_left U hV₁V (CovUV₁.toAmbient_le i ht)
        · simp only [fUV, Fin.append_right] at ht; exact CovUV.toAmbient_le j ht
      · intro hx
        have h' : x ∈ ⨆ j, b1 j := by rw [CovUV.toAmbient_iSup]; exact hx
        rw [Opens.mem_iSup] at h'; obtain ⟨j, hj⟩ := h'
        exact ⟨Fin.natAdd n0 j, by simp only [fUV, Fin.append_right]; exact hj⟩)
  let CovU_b : FinAffineCover U.toScheme := FinAffineCover.ofOpensFamily fU
    (fun t => by
      refine Fin.addCases (fun s => ?_) (fun l => ?_) t
      · simp only [fU, Fin.append_left]
        refine Fin.addCases (fun i => ?_) (fun j => ?_) s
        · simp only [fUV, Fin.append_left]; exact (CovUV₁.toAmbient_le i).trans inf_le_left
        · simp only [fUV, Fin.append_right]; exact (CovUV.toAmbient_le j).trans inf_le_left
      · simp only [fU, Fin.append_right]; exact CovU.toAmbient_le l)
    (fun t => by
      refine Fin.addCases (fun s => ?_) (fun l => ?_) t
      · simp only [fU, Fin.append_left]
        refine Fin.addCases (fun i => ?_) (fun j => ?_) s
        · simp only [fUV, Fin.append_left]; exact CovUV₁.toAmbient_isAffine i
        · simp only [fUV, Fin.append_right]; exact CovUV.toAmbient_isAffine j
      · simp only [fU, Fin.append_right]; exact CovU.toAmbient_isAffine l)
    (by
      apply Opens.ext; ext x
      change x ∈ ⨆ t, fU t ↔ x ∈ U
      simp only [Opens.mem_iSup]
      constructor
      · rintro ⟨t, ht⟩
        revert ht
        refine Fin.addCases (fun s ht => ?_) (fun l ht => ?_) t
        · simp only [fU, Fin.append_left] at ht
          revert ht
          refine Fin.addCases (fun i ht => ?_) (fun j ht => ?_) s
          · simp only [fUV, Fin.append_left] at ht; exact (CovUV₁.toAmbient_le i ht).1
          · simp only [fUV, Fin.append_right] at ht; exact (CovUV.toAmbient_le j ht).1
        · simp only [fU, Fin.append_right] at ht; exact CovU.toAmbient_le l ht
      · intro hx
        have h' : x ∈ ⨆ l, b2 l := by rw [CovU.toAmbient_iSup]; exact hx
        rw [Opens.mem_iSup] at h'; obtain ⟨l, hl⟩ := h'
        exact ⟨Fin.natAdd (n0 + n1) l, by simp only [fU, Fin.append_right]; exact hl⟩)
  let CovV₁_b : FinAffineCover V₁.toScheme := FinAffineCover.ofOpensFamily fV₁
    (fun t => by
      refine Fin.addCases (fun i => ?_) (fun j => ?_) t
      · simp only [fV₁, Fin.append_left]; exact (CovUV₁.toAmbient_le i).trans inf_le_right
      · simp only [fV₁, Fin.append_right]; exact CovV₁.toAmbient_le j)
    (fun t => by
      refine Fin.addCases (fun i => ?_) (fun j => ?_) t
      · simp only [fV₁, Fin.append_left]; exact CovUV₁.toAmbient_isAffine i
      · simp only [fV₁, Fin.append_right]; exact CovV₁.toAmbient_isAffine j)
    (by
      apply Opens.ext; ext x
      change x ∈ ⨆ t, fV₁ t ↔ x ∈ V₁
      simp only [Opens.mem_iSup]
      constructor
      · rintro ⟨t, ht⟩
        revert ht
        refine Fin.addCases (fun i ht => ?_) (fun j ht => ?_) t
        · simp only [fV₁, Fin.append_left] at ht; exact (CovUV₁.toAmbient_le i ht).2
        · simp only [fV₁, Fin.append_right] at ht; exact CovV₁.toAmbient_le j ht
      · intro hx
        have h' : x ∈ ⨆ j, b3 j := by rw [CovV₁.toAmbient_iSup]; exact hx
        rw [Opens.mem_iSup] at h'; obtain ⟨j, hj⟩ := h'
        exact ⟨Fin.natAdd n0 j, by simp only [fV₁, Fin.append_right]; exact hj⟩)
  let CovV_b : FinAffineCover V.toScheme := FinAffineCover.ofOpensFamily fV
    (fun t => by
      refine Fin.addCases (fun s => ?_) (fun l => ?_) t
      · simp only [fV, Fin.append_left]
        refine Fin.addCases (fun r => ?_) (fun l => ?_) s
        · simp only [Fin.append_left]
          refine Fin.addCases (fun i => ?_) (fun j => ?_) r
          · simp only [fUV, Fin.append_left]; exact (CovUV₁.toAmbient_le i).trans (inf_le_right.trans hV₁V)
          · simp only [fUV, Fin.append_right]; exact (CovUV.toAmbient_le j).trans inf_le_right
        · simp only [Fin.append_right]; exact (CovV₁.toAmbient_le l).trans hV₁V
      · simp only [fV, Fin.append_right]; exact CovV.toAmbient_le l)
    (fun t => by
      refine Fin.addCases (fun s => ?_) (fun l => ?_) t
      · simp only [fV, Fin.append_left]
        refine Fin.addCases (fun r => ?_) (fun l => ?_) s
        · simp only [Fin.append_left]
          refine Fin.addCases (fun i => ?_) (fun j => ?_) r
          · simp only [fUV, Fin.append_left]; exact CovUV₁.toAmbient_isAffine i
          · simp only [fUV, Fin.append_right]; exact CovUV.toAmbient_isAffine j
        · simp only [Fin.append_right]; exact CovV₁.toAmbient_isAffine l
      · simp only [fV, Fin.append_right]; exact CovV.toAmbient_isAffine l)
    (by
      apply Opens.ext; ext x
      change x ∈ ⨆ t, fV t ↔ x ∈ V
      simp only [Opens.mem_iSup]
      constructor
      · rintro ⟨t, ht⟩
        revert ht
        refine Fin.addCases (fun s ht => ?_) (fun l ht => ?_) t
        · simp only [fV, Fin.append_left] at ht
          revert ht
          refine Fin.addCases (fun r ht => ?_) (fun l ht => ?_) s
          · simp only [Fin.append_left] at ht
            revert ht
            refine Fin.addCases (fun i ht => ?_) (fun j ht => ?_) r
            · simp only [fUV, Fin.append_left] at ht; exact hV₁V (CovUV₁.toAmbient_le i ht).2
            · simp only [fUV, Fin.append_right] at ht; exact (CovUV.toAmbient_le j ht).2
          · simp only [Fin.append_right] at ht; exact hV₁V (CovV₁.toAmbient_le l ht)
        · simp only [fV, Fin.append_right] at ht; exact CovV.toAmbient_le l ht
      · intro hx
        have h' : x ∈ ⨆ l, b4 l := by rw [CovV.toAmbient_iSup]; exact hx
        rw [Opens.mem_iSup] at h'; obtain ⟨l, hl⟩ := h'
        exact ⟨Fin.natAdd ((n0 + n1) + n3) l, by simp only [fV, Fin.append_right]; exact hl⟩)
  let CovX_b : FinAffineCover X :=
    { m := (((n0 + n1) + n2) + n3) + n4
      open_ := fX
      isAffine := fun t => by
        refine Fin.addCases (fun s => ?_) (fun l => ?_) t
        · simp only [fX, Fin.append_left]
          refine Fin.addCases (fun r => ?_) (fun l => ?_) s
          · simp only [Fin.append_left]
            refine Fin.addCases (fun q => ?_) (fun l => ?_) r
            · simp only [fU, Fin.append_left]
              refine Fin.addCases (fun i => ?_) (fun j => ?_) q
              · simp only [fUV, Fin.append_left]; exact CovUV₁.toAmbient_isAffine i
              · simp only [fUV, Fin.append_right]; exact CovUV.toAmbient_isAffine j
            · simp only [fU, Fin.append_right]; exact CovU.toAmbient_isAffine l
          · simp only [Fin.append_right]; exact CovV₁.toAmbient_isAffine l
        · simp only [fX, Fin.append_right]; exact CovV.toAmbient_isAffine l
      covers := by
        rw [← hUV₁]
        apply Opens.ext; ext x
        change x ∈ ⨆ t, fX t ↔ x ∈ U ⊔ V₁
        simp only [Opens.mem_iSup, Opens.mem_sup]
        constructor
        · rintro _; have : x ∈ (⊤ : X.Opens) := trivial; rw [← hUV₁] at this; exact this
        · rintro (hx | hx)
          · have h' : x ∈ ⨆ l, b2 l := by rw [CovU.toAmbient_iSup]; exact hx
            rw [Opens.mem_iSup] at h'; obtain ⟨l, hl⟩ := h'
            exact ⟨Fin.castAdd n4 (Fin.castAdd n3 (Fin.natAdd (n0 + n1) l)),
              by simp only [fX, fU, Fin.append_left, Fin.append_right]; exact hl⟩
          · have h' : x ∈ ⨆ l, b3 l := by rw [CovV₁.toAmbient_iSup]; exact hx
            rw [Opens.mem_iSup] at h'; obtain ⟨l, hl⟩ := h'
            exact ⟨Fin.castAdd n4 (Fin.natAdd ((n0 + n1) + n2) l),
              by simp only [fX, Fin.append_left, Fin.append_right]; exact hl⟩ }
  let ρX_XV : Fin ((n0 + n1) + n2) → Fin ((((n0 + n1) + n2) + n3) + n4) :=
    fun t => Fin.castAdd n4 (Fin.castAdd n3 t)
  let ρV_XV : Fin (n0 + n1) → Fin (((n0 + n1) + n3) + n4) :=
    fun s => Fin.castAdd n4 (Fin.castAdd n3 s)
  let πV_XV : Fin (((n0 + n1) + n3) + n4) → Fin ((((n0 + n1) + n2) + n3) + n4) :=
    Fin.addCases
      (fun s => Fin.castAdd n4 (Fin.addCases
        (fun r => Fin.castAdd n3 (Fin.castAdd n2 r))
        (fun l => Fin.natAdd ((n0 + n1) + n2) l) s))
      (fun l => Fin.natAdd (((n0 + n1) + n2) + n3) l)
  let πUV_XV : Fin (n0 + n1) → Fin ((n0 + n1) + n2) := Fin.castAdd n2
  let ρV₁ : Fin n0 → Fin (n0 + n3) := Fin.castAdd n3
  let πV₁_V : Fin (n0 + n3) → Fin (((n0 + n1) + n3) + n4) :=
    Fin.addCases
      (fun i => Fin.castAdd n4 (Fin.castAdd n3 (Fin.castAdd n1 i)))
      (fun l => Fin.castAdd n4 (Fin.natAdd (n0 + n1) l))
  let πUV₁_UV : Fin n0 → Fin (n0 + n1) := Fin.castAdd n1
  have hρX_XV : ∀ t, CovU_b.open_ t ≤ U.ι ⁻¹ᵁ CovX_b.open_ (ρX_XV t) := fun t x hx => by
    let t' : Fin ((n0 + n1) + n2) := t
    change U.ι x ∈ fX (Fin.castAdd n4 (Fin.castAdd n3 t'))
    simp only [fX, Fin.append_left]; exact hx
  have hρV_XV : ∀ s, CovUV_b.open_ s ≤ (X.homOfLE (inf_le_right : U ⊓ V ≤ V)) ⁻¹ᵁ CovV_b.open_ (ρV_XV s) :=
    fun s x hx => by
      let s' : Fin (n0 + n1) := s
      change V.ι (X.homOfLE (inf_le_right : U ⊓ V ≤ V) x) ∈ fV (Fin.castAdd n4 (Fin.castAdd n3 s'))
      rw [← Scheme.Hom.comp_apply, Scheme.homOfLE_ι]
      simp only [fV, Fin.append_left]; exact hx
  have hπV_XV : ∀ t, CovV_b.open_ t ≤ V.ι ⁻¹ᵁ CovX_b.open_ (πV_XV t) := fun t x hx => by
    let t' : Fin (((n0 + n1) + n3) + n4) := t
    change V.ι x ∈ fV t' at hx
    change V.ι x ∈ fX (πV_XV t')
    revert hx
    refine Fin.addCases (fun s hx => ?_) (fun l hx => ?_) t'
    · simp only [πV_XV, Fin.addCases_left, fX, Fin.append_left]
      simp only [fV, Fin.append_left] at hx
      revert hx
      refine Fin.addCases (fun r hx => ?_) (fun l hx => ?_) s
      · simp only [Fin.addCases_left, Fin.append_left, fU]
        simpa only [Fin.append_left] using hx
      · simp only [Fin.addCases_right, Fin.append_right]
        simpa only [Fin.append_right] using hx
    · simp only [πV_XV, Fin.addCases_right, fX, Fin.append_right]
      simpa only [fV, Fin.append_right] using hx
  have hπUV_XV : ∀ s, CovUV_b.open_ s ≤ (X.homOfLE (inf_le_left : U ⊓ V ≤ U)) ⁻¹ᵁ CovU_b.open_ (πUV_XV s) :=
    fun s x hx => by
      let s' : Fin (n0 + n1) := s
      change U.ι (X.homOfLE (inf_le_left : U ⊓ V ≤ U) x) ∈ fU (Fin.castAdd n2 s')
      rw [← Scheme.Hom.comp_apply, Scheme.homOfLE_ι]
      simp only [fU, Fin.append_left]; exact hx
  have hρV₁ : ∀ i, CovUV₁.open_ i ≤ (X.homOfLE (inf_le_right : U ⊓ V₁ ≤ V₁)) ⁻¹ᵁ CovV₁_b.open_ (ρV₁ i) :=
    fun i x hx => by
      change V₁.ι (X.homOfLE (inf_le_right : U ⊓ V₁ ≤ V₁) x) ∈ fV₁ (Fin.castAdd n3 i)
      rw [← Scheme.Hom.comp_apply, Scheme.homOfLE_ι]
      simp only [fV₁, Fin.append_left]; exact ⟨x, hx, rfl⟩
  have hπV₁_V : ∀ t, CovV₁_b.open_ t ≤ (X.homOfLE hV₁V) ⁻¹ᵁ CovV_b.open_ (πV₁_V t) := fun t x hx => by
    let t' : Fin (n0 + n3) := t
    change V₁.ι x ∈ fV₁ t' at hx
    change V.ι (X.homOfLE hV₁V x) ∈ fV (πV₁_V t')
    rw [← Scheme.Hom.comp_apply, Scheme.homOfLE_ι]
    revert hx
    refine Fin.addCases (fun i hx => ?_) (fun l hx => ?_) t'
    · simp only [πV₁_V, Fin.addCases_left, fV, Fin.append_left, fUV]
      simpa only [fV₁, Fin.append_left] using hx
    · simp only [πV₁_V, Fin.addCases_right, fV, Fin.append_left, Fin.append_right]
      simpa only [fV₁, Fin.append_right] using hx
  have hπUV₁_UV : ∀ i, CovUV₁.open_ i ≤ (X.homOfLE (inf_le_inf_left U hV₁V)) ⁻¹ᵁ CovUV_b.open_ (πUV₁_UV i) :=
    fun i x hx => by
      change (U ⊓ V).ι (X.homOfLE (inf_le_inf_left U hV₁V) x) ∈ fUV (Fin.castAdd n1 i)
      rw [← Scheme.Hom.comp_apply, Scheme.homOfLE_ι]
      simp only [fUV, Fin.append_left]; exact ⟨x, hx, rfl⟩
  let Q_XV : ExcisionCoverQuad U V :=
    { CovX := CovX_b, CovU := CovU_b, CovV := CovV_b, CovUV := CovUV_b
      ρX := ρX_XV, hρX := hρX_XV, ρV := ρV_XV, hρV := hρV_XV
      πV := πV_XV, hπV := hπV_XV, πUV := πUV_XV, hπUV := hπUV_XV
      hidx := by
        funext s
        let s' : Fin (n0 + n1) := s
        change πV_XV (ρV_XV s') = ρX_XV (πUV_XV s')
        simp [πV_XV, ρV_XV, ρX_XV, πUV_XV] }
  let Q_XV₁ : ExcisionCoverQuad U V₁ :=
    { CovX := CovX_b, CovU := CovU_b, CovV := CovV₁_b, CovUV := CovUV₁
      ρX := ρX_XV, hρX := hρX_XV, ρV := ρV₁, hρV := hρV₁
      πV := πV_XV ∘ πV₁_V
      hπV := fun t x hx => by
        have h1 : X.homOfLE hV₁V x ∈ CovV_b.open_ (πV₁_V t) := hπV₁_V t hx
        have h2 : V.ι (X.homOfLE hV₁V x) ∈ CovX_b.open_ (πV_XV (πV₁_V t)) := hπV_XV _ h1
        have hpt : V.ι (X.homOfLE hV₁V x) = V₁.ι x := by
          rw [← Scheme.Hom.comp_apply, Scheme.homOfLE_ι]
        change V₁.ι x ∈ CovX_b.open_ (πV_XV (πV₁_V t))
        rwa [← hpt]
      πUV := πUV_XV ∘ πUV₁_UV
      hπUV := fun i x hx => by
        have h1 : X.homOfLE (inf_le_inf_left U hV₁V) x ∈ CovUV_b.open_ (πUV₁_UV i) := hπUV₁_UV i hx
        have h2 : X.homOfLE (inf_le_left : U ⊓ V ≤ U) (X.homOfLE (inf_le_inf_left U hV₁V) x) ∈
            CovU_b.open_ (πUV_XV (πUV₁_UV i)) := hπUV_XV _ h1
        have hhom : X.homOfLE (inf_le_inf_left U hV₁V) ≫ X.homOfLE (inf_le_left : U ⊓ V ≤ U) =
            X.homOfLE (inf_le_left : U ⊓ V₁ ≤ U) := by
          rw [← cancel_mono U.ι, Category.assoc, Scheme.homOfLE_ι, Scheme.homOfLE_ι, Scheme.homOfLE_ι]
        have hpt : X.homOfLE (inf_le_left : U ⊓ V ≤ U) (X.homOfLE (inf_le_inf_left U hV₁V) x) =
            X.homOfLE (inf_le_left : U ⊓ V₁ ≤ U) x := by
          rw [← Scheme.Hom.comp_apply, hhom]
        change X.homOfLE (inf_le_left : U ⊓ V₁ ≤ U) x ∈ CovU_b.open_ (πUV_XV (πUV₁_UV i))
        rwa [← hpt]
      hidx := by
        funext i
        let i' : Fin n0 := i
        change πV_XV (πV₁_V (ρV₁ i')) = ρX_XV (πUV_XV (πUV₁_UV i'))
        simp [πV_XV, πV₁_V, ρV₁, ρX_XV, πUV_XV, πUV₁_UV] }
  rw [Q.isQuasiIso_iff sX Q_XV]
  have h13 : (Q_XV₁.map sX).IsQuasiIso := hQ₁ Q_XV₁
  have hsq23 : (pullbackChainMap (f := X.homOfLE (inf_le_right : U ⊓ V₁ ≤ V₁)) (sY := V₁.ι ≫ sX)
        (by rw [← Category.assoc, Scheme.homOfLE_ι]) CovUV₁ CovV₁_b ρV₁ hρV₁).comp
      (pullbackChainMap (f := X.homOfLE hV₁V) (sY := V.ι ≫ sX)
        (by rw [← Category.assoc, Scheme.homOfLE_ι]) CovV₁_b CovV_b πV₁_V hπV₁_V) =
      (pullbackChainMap (f := X.homOfLE (inf_le_inf_left U hV₁V)) (sY := (U ⊓ V).ι ≫ sX)
        (by rw [← Category.assoc, Scheme.homOfLE_ι]) CovUV₁ CovUV_b πUV₁_UV hπUV₁_UV).comp
      (pullbackChainMap (f := X.homOfLE (inf_le_right : U ⊓ V ≤ V)) (sY := V.ι ≫ sX)
        (by rw [← Category.assoc, Scheme.homOfLE_ι]) CovUV_b CovV_b ρV_XV hρV_XV) :=
    pullbackChainMap_comm_sq _ _ _ _
      (by rw [← cancel_mono V.ι, Category.assoc, Category.assoc, Scheme.homOfLE_ι, Scheme.homOfLE_ι,
          Scheme.homOfLE_ι, Scheme.homOfLE_ι])
      CovV_b CovV₁_b CovUV_b CovUV₁ πV₁_V hπV₁_V ρV_XV hρV_XV ρV₁ hρV₁ πUV₁_UV hπUV₁_UV
      (by funext i; change πV₁_V (ρV₁ i) = ρV_XV (πUV₁_UV i); dsimp only [πV₁_V, ρV₁, ρV_XV, πUV₁_UV]; exact Fin.addCases_left i)
  let φ23 := KComplex.fibMap
    (pullbackChainMap (f := X.homOfLE hV₁V) (sY := V.ι ≫ sX)
      (by rw [← Category.assoc, Scheme.homOfLE_ι]) CovV₁_b CovV_b πV₁_V hπV₁_V)
    (pullbackChainMap (f := X.homOfLE (inf_le_inf_left U hV₁V)) (sY := (U ⊓ V).ι ≫ sX)
      (by rw [← Category.assoc, Scheme.homOfLE_ι]) CovUV₁ CovUV_b πUV₁_UV hπUV₁_UV)
    hsq23
  -- Prove `φ23.IsQuasiIso` via `ExcisionCoverQuad.isQuasiIso_of_le_h23` and finish by 2-out-of-3!
  have h23 : φ23.IsQuasiIso :=
    ExcisionCoverQuad.isQuasiIso_of_le_h23 sX hV₁V CovV_b CovUV_b CovV₁_b CovUV₁
      ρV_XV hρV_XV ρV₁ hρV₁ πV₁_V hπV₁_V πUV₁_UV hπUV₁_UV
      (by funext i; change πV₁_V (ρV₁ i) = ρV_XV (πUV₁_UV i); dsimp only [πV₁_V, ρV₁, ρV_XV, πUV₁_UV]; exact Fin.addCases_left i)
      hsq23 hQ₂
  exact ExcisionCoverQuad.isQuasiIso_of_le_hcomp sX hV₁V
    CovX_b CovU_b CovV_b CovUV_b CovV₁_b CovUV₁
    ρX_XV hρX_XV ρV_XV hρV_XV πV_XV hπV_XV πUV_XV hπUV_XV Q_XV.hidx
    ρV₁ hρV₁ πV₁_V hπV₁_V πUV₁_UV hπUV₁_UV Q_XV₁.hπV Q_XV₁.hπUV Q_XV₁.hidx
    hsq23 h23 h13

end ExcisionLeProof

end HodgeComputer.CechDeRham

end

open CategoryTheory AlgebraicGeometry Opposite TopologicalSpace HodgeComputer.CechDeRham

universe u

theorem solution {K : Type u} [CommRing K] {X : Scheme.{u}} [X.IsSeparated]
    (sX : X ⟶ Spec (CommRingCat.of K)) {U V V₁ : X.Opens} (hV₁V : V₁ ≤ V) (hUV₁ : U ⊔ V₁ = ⊤)
    (CovV₁ : FinAffineCover V₁.toScheme)
    (hQ₁ : ∀ Q₁ : ExcisionCoverQuad U V₁, (Q₁.map sX).IsQuasiIso)
    (hQ₂ : ∀ Q₂ : ExcisionCoverQuad (V.ι ⁻¹ᵁ U) (V.ι ⁻¹ᵁ V₁), (Q₂.map (V.ι ≫ sX)).IsQuasiIso)
    (Q : ExcisionCoverQuad U V) : (Q.map sX).IsQuasiIso :=
  HodgeComputer.CechDeRham.ExcisionCoverQuad.isQuasiIso_of_le sX hV₁V hUV₁ CovV₁ hQ₁ hQ₂ Q
