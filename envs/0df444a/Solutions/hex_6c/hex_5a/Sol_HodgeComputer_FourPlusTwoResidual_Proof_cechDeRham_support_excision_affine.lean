-- Prove2me | solution 1 for HodgeComputer.FourPlusTwoResidual.Proof.cechDeRham_support_excision_affine
-- status  : ACCEPTED   (prove)
-- author  : @benediamond
-- created : 2026-12-02T16:21:22.214498+00:00
-- url     : https://prove2.me/submissions/161e0eec-96d1-499c-80dd-936d06d9b4c7

import Definitions.hex_92.hex_33.Def_HodgeComputerFormal_CechDeRham_SupportExcision

set_option autoImplicit false

noncomputable section

open CategoryTheory AlgebraicGeometry Opposite TopologicalSpace

namespace HodgeComputer.CechDeRham

universe u

section ExcisionAffineProof

variable {K : Type u} [CommRing K]

theorem ExcisionCoverQuad.isQuasiIso_of_isAffineOpen {X : Scheme.{u}} [X.IsSeparated]
    (sX : X ⟶ Spec (CommRingCat.of K)) {U V : X.Opens}
    (hV : IsAffineOpen V) (hUV : U ⊔ V = ⊤) (Q : ExcisionCoverQuad U V) :
    (Q.map sX).IsQuasiIso := by
  let CovU := Q.CovU
  let m := CovU.m
  let openX : Fin (m + 1) → X.Opens := Fin.snoc CovU.toAmbient V
  have hopenX_aff : ∀ k, IsAffineOpen (openX k) :=
    Fin.lastCases (by simp [openX, hV]) (fun i => by simp [openX, CovU.toAmbient_isAffine])
  have hopenX_cov : ⨆ k, openX k = ⊤ := by
    rw [← hUV]
    apply Opens.ext; ext x
    change x ∈ ⨆ k, openX k ↔ x ∈ U ⊔ V
    simp only [Opens.mem_iSup, Opens.mem_sup]
    constructor
    · rintro ⟨k, hk⟩
      revert hk
      refine Fin.lastCases (fun hk => ?_) (fun i hk => ?_) k
      · simp only [openX, Fin.snoc_last] at hk; exact Or.inr hk
      · simp only [openX, Fin.snoc_castSucc] at hk; exact Or.inl (CovU.toAmbient_le i hk)
    · rintro (hx | hx)
      · have hx' : x ∈ ⨆ i, CovU.toAmbient i := by rw [CovU.toAmbient_iSup]; exact hx
        rw [Opens.mem_iSup] at hx'; obtain ⟨i, hi⟩ := hx'
        exact ⟨i.castSucc, by simp [openX, hi]⟩
      · exact ⟨Fin.last m, by simp [openX, hx]⟩
  let CovX : FinAffineCover X := ⟨m + 1, openX, hopenX_aff, hopenX_cov⟩
  let openV_amb : Fin (m + 1) → X.Opens := fun k => openX k ⊓ V
  let CovV : FinAffineCover V.toScheme := FinAffineCover.ofOpensFamily openV_amb
    (fun _ => inf_le_right) (fun k => (hopenX_aff k).inf hV)
    (by
      apply Opens.ext; ext x
      change x ∈ ⨆ k, openX k ⊓ V ↔ x ∈ V
      simp only [Opens.mem_iSup, Opens.mem_inf]
      constructor
      · rintro ⟨_, _, h2⟩; exact h2
      · intro hx; exact ⟨Fin.last m, by simp [openX, hx], hx⟩)
  let CovUV : FinAffineCover (U ⊓ V).toScheme := FinAffineCover.ofOpensFamily
    (fun i : Fin m => CovU.toAmbient i ⊓ V)
    (fun i => inf_le_inf_right V (CovU.toAmbient_le i))
    (fun i => (CovU.toAmbient_isAffine i).inf hV)
    (by
      apply Opens.ext; ext x
      change x ∈ ⨆ i, CovU.toAmbient i ⊓ V ↔ x ∈ U ⊓ V
      simp only [Opens.mem_iSup, Opens.mem_inf]
      constructor
      · rintro ⟨i, h1, h2⟩; exact ⟨CovU.toAmbient_le i h1, h2⟩
      · rintro ⟨hxU, hxV⟩
        have hx' : x ∈ ⨆ i, CovU.toAmbient i := by rw [CovU.toAmbient_iSup]; exact hxU
        rw [Opens.mem_iSup] at hx'; obtain ⟨i, hi⟩ := hx'
        exact ⟨i, hi, hxV⟩)
  let Q₀ : ExcisionCoverQuad U V :=
    { CovX := CovX
      CovU := CovU
      CovV := CovV
      CovUV := CovUV
      ρX := Fin.castSucc
      hρX := fun i x hx => by
        change U.ι x ∈ openX i.castSucc
        simp only [openX, Fin.snoc_castSucc]; exact ⟨x, hx, rfl⟩
      ρV := Fin.castSucc
      hρV := fun i x hx => by
        change (U ⊓ V).ι x ∈ CovU.toAmbient i ⊓ V at hx
        change V.ι (X.homOfLE (inf_le_right : U ⊓ V ≤ V) x) ∈ openX i.castSucc ⊓ V
        rw [← Scheme.Hom.comp_apply, Scheme.homOfLE_ι]
        have hsnoc : openX i.castSucc = CovU.toAmbient i :=
          Fin.snoc_castSucc (α := fun _ => X.Opens) V CovU.toAmbient i
        rw [hsnoc]; exact hx
      πV := id
      hπV := fun _ _ hx => hx.1
      πUV := id
      hπUV := fun i x hx => by
        have h1 : U.ι (X.homOfLE (inf_le_left : U ⊓ V ≤ U) x) ∈ CovU.toAmbient i := by
          rw [← Scheme.Hom.comp_apply, Scheme.homOfLE_ι]; exact hx.1
        exact (Scheme.Opens.mem_ι_image_iff U).mp h1
      hidx := rfl }
  rw [Q.isQuasiIso_iff sX Q₀]
  let φX := pullbackChainMap (f := U.ι) (sY := sX) rfl Q₀.CovU Q₀.CovX Q₀.ρX Q₀.hρX
  let φV := pullbackChainMap (f := X.homOfLE (inf_le_right : U ⊓ V ≤ V))
    (sY := V.ι ≫ sX) (by rw [← Category.assoc, Scheme.homOfLE_ι]) Q₀.CovUV Q₀.CovV Q₀.ρV Q₀.hρV
  let pV := pullbackChainMap (f := V.ι) (sY := sX) rfl Q₀.CovV Q₀.CovX Q₀.πV Q₀.hπV
  -- Helper: bijectivity of `deRhamMap` on pure-`U` tuples for `φX` and `φV`!
  have hbiX : ∀ {q : ℕ} (α : Fin (q + 1) → Fin m) (p : ℕ),
      Function.Bijective
        (deRhamMap (secPullback (f := U.ι) (sY := sX) rfl
          (show CovU.inter α ≤ U.ι ⁻¹ᵁ CovX.inter (Fin.castSucc ∘ α) from
            fun x hx => (mem_opensInter _ _ _).mpr fun k => Q₀.hρX (α k) (opensInter_le CovU.open_ α k hx))) p) := by
    intro q α p
    have hEq : CovU.inter α = U.ι ⁻¹ᵁ CovX.inter (Fin.castSucc ∘ α) := by
      apply Opens.ext; ext x
      change x ∈ opensInter CovU.open_ α ↔ U.ι x ∈ opensInter openX (Fin.castSucc ∘ α)
      simp only [mem_opensInter, Function.comp_apply, openX, Fin.snoc_castSucc,
        FinAffineCover.toAmbient]
      exact forall_congr' fun k => (Scheme.Opens.mem_ι_image_iff U).symm
    have hle : CovX.inter (Fin.castSucc ∘ α) ≤ U :=
      (opensInter_le openX (Fin.castSucc ∘ α) 0).trans (by
        simp only [Function.comp_apply, openX, Fin.snoc_castSucc]; exact CovU.toAmbient_le _)
    have haux : ∀ (W₁ : U.toScheme.Opens) (hW : W₁ = U.ι ⁻¹ᵁ CovX.inter (Fin.castSucc ∘ α))
        (hle' : W₁ ≤ U.ι ⁻¹ᵁ CovX.inter (Fin.castSucc ∘ α)),
        Function.Bijective (deRhamMap (secPullback (f := U.ι) (sY := sX) rfl hle') p) := by
      intro W₁ hW hle'; subst hW
      exact deRhamMap_openImmersion_bijective sX U (CovX.inter (Fin.castSucc ∘ α)) hle p
    exact haux (CovU.inter α) hEq _
  have hbiV : ∀ {q : ℕ} (α : Fin (q + 1) → Fin m) (p : ℕ),
      Function.Bijective
        (deRhamMap (secPullback (f := X.homOfLE (inf_le_right : U ⊓ V ≤ V)) (sY := V.ι ≫ sX)
          (by rw [← Category.assoc, Scheme.homOfLE_ι])
          (show CovUV.inter α ≤ (X.homOfLE inf_le_right) ⁻¹ᵁ CovV.inter (Fin.castSucc ∘ α) from
            fun x hx => (mem_opensInter _ _ _).mpr fun k => Q₀.hρV (α k) (opensInter_le CovUV.open_ α k hx))) p) := by
    intro q α p
    have hopen_eq : (U ⊓ V).ι ''ᵁ CovUV.inter α = V.ι ''ᵁ CovV.inter (Fin.castSucc ∘ α) := by
      let γ : Fin (q + 1) → Fin CovV.m := Fin.castSucc ∘ α
      apply Opens.ext; ext x
      constructor
      · rintro ⟨⟨x', hx'⟩, hx1, rfl⟩
        have hx1' : ∀ k, (⟨x', hx'⟩ : (U ⊓ V).toScheme) ∈ CovUV.open_ (α k) :=
          (mem_opensInter _ _ _).mp hx1
        refine ⟨⟨x', hx'.2⟩, (mem_opensInter _ _ _).mpr fun k => ?_, rfl⟩
        change x' ∈ openX (α k).castSucc ⊓ V
        simp only [openX, Fin.snoc_castSucc]
        exact hx1' k
      · rintro ⟨⟨x', hx'⟩, hx1, rfl⟩
        have hx1' : ∀ k, (⟨x', hx'⟩ : V.toScheme) ∈ CovV.open_ (γ k) :=
          (mem_opensInter _ _ _).mp hx1
        have hmem0 : x' ∈ CovU.toAmbient (α 0) ⊓ V := by
          have h0 := hx1' 0
          change x' ∈ openX (α 0).castSucc ⊓ V at h0
          simpa only [openX, Fin.snoc_castSucc] using h0
        refine ⟨⟨x', ⟨CovU.toAmbient_le (α 0) hmem0.1, hx'⟩⟩, (mem_opensInter _ _ _).mpr fun k => ?_, rfl⟩
        have hk := hx1' k
        change x' ∈ openX (α k).castSucc ⊓ V at hk
        have hsnoc : openX (α k).castSucc = CovU.toAmbient (α k) :=
          Fin.snoc_castSucc (α := fun _ => X.Opens) V CovU.toAmbient (α k)
        rw [hsnoc] at hk
        exact hk
    have hW_le_UV : (U ⊓ V).ι ''ᵁ CovUV.inter α ≤ U ⊓ V := (U ⊓ V).ι_image_le _
    have hW_le_V : (U ⊓ V).ι ''ᵁ CovUV.inter α ≤ V := hW_le_UV.trans inf_le_right
    have hUV_eq : CovUV.inter α = (U ⊓ V).ι ⁻¹ᵁ ((U ⊓ V).ι ''ᵁ CovUV.inter α) := by
      apply Opens.ext; ext x; exact (Scheme.Opens.mem_ι_image_iff (U ⊓ V)).symm
    have hV_eq : CovV.inter (Fin.castSucc ∘ α) = V.ι ⁻¹ᵁ ((U ⊓ V).ι ''ᵁ CovUV.inter α) := by
      rw [hopen_eq]; apply Opens.ext; ext x; exact (Scheme.Opens.mem_ι_image_iff V).symm
    have hbi1 : Function.Bijective
        (deRhamMap (secPullback (f := (U ⊓ V).ι) (sY := sX) rfl (le_of_eq hUV_eq)) p) := by
      have haux : ∀ (W₁ : (U ⊓ V).toScheme.Opens)
          (hW : W₁ = (U ⊓ V).ι ⁻¹ᵁ ((U ⊓ V).ι ''ᵁ CovUV.inter α))
          (hle' : W₁ ≤ (U ⊓ V).ι ⁻¹ᵁ ((U ⊓ V).ι ''ᵁ CovUV.inter α)),
          Function.Bijective (deRhamMap (secPullback (f := (U ⊓ V).ι) (sY := sX) rfl hle') p) := by
        intro W₁ hW hle'; subst hW
        exact deRhamMap_openImmersion_bijective sX (U ⊓ V) _ hW_le_UV p
      exact haux _ hUV_eq _
    have hbi2 : Function.Bijective
        (deRhamMap (secPullback (f := V.ι) (sY := sX) rfl (le_of_eq hV_eq)) p) := by
      have haux : ∀ (W₁ : V.toScheme.Opens)
          (hW : W₁ = V.ι ⁻¹ᵁ ((U ⊓ V).ι ''ᵁ CovUV.inter α))
          (hle' : W₁ ≤ V.ι ⁻¹ᵁ ((U ⊓ V).ι ''ᵁ CovUV.inter α)),
          Function.Bijective (deRhamMap (secPullback (f := V.ι) (sY := sX) rfl hle') p) := by
        intro W₁ hW hle'; subst hW
        exact deRhamMap_openImmersion_bijective sX V _ hW_le_V p
      exact haux _ hV_eq _
    have hcomp_dR :
        ((deRhamMap (secPullback (f := X.homOfLE (inf_le_right : U ⊓ V ≤ V)) (sY := V.ι ≫ sX)
            (by rw [← Category.assoc, Scheme.homOfLE_ι])
            (show CovUV.inter α ≤ (X.homOfLE inf_le_right) ⁻¹ᵁ CovV.inter (Fin.castSucc ∘ α) from
              fun x hx => (mem_opensInter _ _ _).mpr fun k => Q₀.hρV (α k) (opensInter_le CovUV.open_ α k hx))) p) ∘
         (deRhamMap (secPullback (f := V.ι) (sY := sX) rfl (le_of_eq hV_eq)) p)) =
        (deRhamMap (secPullback (f := (U ⊓ V).ι) (sY := sX) rfl (le_of_eq hUV_eq)) p) := by
      funext ω
      rw [Function.comp_apply, ← deRhamMap_comp_apply]
      refine congrArg (fun φ => deRhamMap φ p ω) ?_
      ext a
      change (V.ι.appLE _ _ _ ≫ (X.homOfLE inf_le_right).appLE _ _ _).hom a =
        ((U ⊓ V).ι.appLE _ _ _).hom a
      rw [Scheme.Hom.appLE_comp_appLE]
      have hhi := Scheme.homOfLE_ι X (inf_le_right : U ⊓ V ≤ V)
      have hf : ∀ (f₁ f₂ : (U ⊓ V).toScheme ⟶ X) (hfeq : f₁ = f₂)
          (p1 : CovUV.inter α ≤ f₁ ⁻¹ᵁ ((U ⊓ V).ι ''ᵁ CovUV.inter α))
          (p2 : CovUV.inter α ≤ f₂ ⁻¹ᵁ ((U ⊓ V).ι ''ᵁ CovUV.inter α)),
          (f₁.appLE _ _ p1).hom a = (f₂.appLE _ _ p2).hom a := by
        intro f₁ f₂ hfeq p1 p2; subst hfeq; rfl
      exact hf _ _ hhi _ _
    exact (Function.Bijective.of_comp_iff _ hbi2).mp (hcomp_dR.symm ▸ hbi1)
  have hsurjX : ∀ d, Function.Surjective (φX.f d) := by
    intro d; cases d with
    | negSucc _ => intro y; cases y; exact ⟨0, rfl⟩
    | ofNat deg =>
      intro y
      refine ⟨fun p q h α =>
        if hall : ∀ k, α k ≠ Fin.last m then
          let α' : Fin (q + 1) → Fin m := fun k => (α k).castPred (hall k)
          have hα : Fin.castSucc ∘ α' = α := funext fun k => Fin.castSucc_castPred (α k) (hall k)
          deRhamSecRes sX (le_of_eq (by rw [hα])) p
            ((Equiv.ofBijective _ (hbiX α' p)).symm (y p q h α'))
        else 0, ?_⟩
      funext p q h α
      have hall : ∀ k, (Fin.castSucc ∘ α) k ≠ Fin.last m := fun k => Fin.castSucc_ne_last (α k)
      change deRhamMap (secPullback (f := U.ι) (sY := sX) rfl _) p
        (if hall' : ∀ k, (Fin.castSucc ∘ α) k ≠ Fin.last m then _ else 0) = y p q h α
      rw [dif_pos hall]
      have hα' : (fun k => ((Fin.castSucc ∘ α) k).castPred (hall k)) = α :=
        funext fun k => Fin.castPred_castSucc
      have hfin : ∀ (β : Fin (q + 1) → Fin m) (hβ : β = α)
          (hEq : CovX.inter (Fin.castSucc ∘ α) = CovX.inter (Fin.castSucc ∘ β))
          (hle : CovU.inter α ≤ U.ι ⁻¹ᵁ CovX.inter (Fin.castSucc ∘ α)),
          deRhamMap (secPullback (f := U.ι) (sY := sX) rfl hle) p
            (deRhamSecRes sX (le_of_eq hEq) p
              ((Equiv.ofBijective _ (hbiX β p)).symm (y p q h β))) = y p q h α := by
        intro β hβ hEq hle; subst hβ
        rw [deRhamSecRes_id, LinearMap.id_apply]
        exact (Equiv.ofBijective _ (hbiX β p)).apply_symm_apply (y p q h β)
      exact hfin _ hα' (by rw [hα']) _
  have hsurjV : ∀ d, Function.Surjective (φV.f d) := by
    intro d; cases d with
    | negSucc _ => intro y; cases y; exact ⟨0, rfl⟩
    | ofNat deg =>
      intro y
      refine ⟨fun p q h α =>
        let α0 : Fin (q + 1) → Fin (m + 1) := α
        if hall : ∀ k, α0 k ≠ Fin.last m then
          let α' : Fin (q + 1) → Fin m := fun k => (α0 k).castPred (hall k)
          have hα : Fin.castSucc ∘ α' = α0 := funext fun k => Fin.castSucc_castPred (α0 k) (hall k)
          deRhamSecRes (V.ι ≫ sX) (le_of_eq (congrArg (opensInter CovV.open_) hα.symm)) p
            ((Equiv.ofBijective _ (hbiV α' p)).symm (y p q h α'))
        else 0, ?_⟩
      funext p q h α
      let γ : Fin (q + 1) → Fin (m + 1) := Fin.castSucc ∘ α
      have hall : ∀ k, γ k ≠ Fin.last m := fun k => Fin.castSucc_ne_last (α k)
      change deRhamMap (secPullback (f := X.homOfLE (inf_le_right : U ⊓ V ≤ V)) (sY := V.ι ≫ sX)
          (by rw [← Category.assoc, Scheme.homOfLE_ι]) _) p
        (if hall' : ∀ k, γ k ≠ Fin.last m then _ else 0) = y p q h α
      rw [dif_pos hall]
      have hα' : (fun k => (γ k).castPred (hall k)) = α :=
        funext fun k => Fin.castPred_castSucc
      have hfin : ∀ (β : Fin (q + 1) → Fin m) (hβ : β = α)
          (hEq : CovV.inter (Fin.castSucc ∘ α) = CovV.inter (Fin.castSucc ∘ β))
          (hle : Q₀.CovUV.inter α ≤
            X.homOfLE (inf_le_right : U ⊓ V ≤ V) ⁻¹ᵁ CovV.inter (Fin.castSucc ∘ α)),
          deRhamMap (secPullback (f := X.homOfLE (inf_le_right : U ⊓ V ≤ V)) (sY := V.ι ≫ sX)
              (by rw [← Category.assoc, Scheme.homOfLE_ι]) hle) p
            (deRhamSecRes (V.ι ≫ sX) (le_of_eq hEq) p
              ((Equiv.ofBijective _ (hbiV β p)).symm (y p q h β))) = y p q h α := by
        intro β hβ hEq hle; subst hβ
        rw [deRhamSecRes_id, LinearMap.id_apply]
        exact (Equiv.ofBijective _ (hbiV β p)).apply_symm_apply (y p q h β)
      exact hfin _ hα' (by rw [hα']) _
  let pUV := pullbackChainMap (f := X.homOfLE (inf_le_left : U ⊓ V ≤ U)) (sY := U.ι ≫ sX)
    (by rw [← Category.assoc, Scheme.homOfLE_ι]) Q₀.CovUV Q₀.CovU Q₀.πUV Q₀.hπUV
  let kerMap : KChainMap (KComplex.ker φX) (KComplex.ker φV) :=
    { f := fun d =>
        { toFun := fun a => ⟨pV.f d a.1, by
            rw [LinearMap.mem_ker]
            have hpt := LinearMap.congr_fun (congrArg (fun ψ => ψ.f d) (Q₀.comm_sq sX)) a.1
            change φV.f d (pV.f d a.1) = pUV.f d (φX.f d a.1) at hpt
            rw [hpt, LinearMap.mem_ker.mp a.2, map_zero]⟩
          map_add' := fun _ _ => Subtype.ext (map_add (pV.f d) _ _)
          map_smul' := fun r a => Subtype.ext (map_smul (pV.f d) r a.1) }
      comm := fun d => LinearMap.ext fun a => Subtype.ext (pV.comm_apply d a.1) }
  have hkerMap_qis : kerMap.IsQuasiIso := by
    have hbij_f : ∀ d, Function.Bijective (kerMap.f d) := by
      intro d; cases d with
      | negSucc _ =>
        exact ⟨fun a b _ => Subtype.ext (by cases a.1; cases b.1; rfl),
          fun y => ⟨0, Subtype.ext (by cases y.1; rfl)⟩⟩
      | ofNat deg =>
        have hhit_bi : ∀ {q : ℕ} (α : Fin (q + 1) → Fin (m + 1)) (p : ℕ)
            (hhit : ∃ k, α k = Fin.last m),
            Function.Bijective
              (deRhamMap (secPullback (f := V.ι) (sY := sX) rfl
                (show CovV.inter α ≤ V.ι ⁻¹ᵁ CovX.inter (id ∘ α) from
                  fun x hx => (mem_opensInter _ _ _).mpr fun k => (opensInter_le CovV.open_ α k hx).1)) p) := by
          intro q α p ⟨k₀, hk₀⟩
          have hleV : CovX.inter α ≤ V :=
            (opensInter_le openX α k₀).trans (by rw [hk₀]; simp [openX])
          have hEq : CovV.inter α = V.ι ⁻¹ᵁ CovX.inter α := by
            apply Opens.ext; ext x
            change x ∈ opensInter CovV.open_ α ↔ V.ι x ∈ opensInter openX α
            simp only [mem_opensInter, CovV, FinAffineCover.ofOpensFamily, openV_amb]
            exact ⟨fun h k => (h k).1, fun h k => ⟨h k, x.2⟩⟩
          have haux : ∀ (W₁ : V.toScheme.Opens) (hW : W₁ = V.ι ⁻¹ᵁ CovX.inter α)
              (hle' : W₁ ≤ V.ι ⁻¹ᵁ CovX.inter α),
              Function.Bijective (deRhamMap (secPullback (f := V.ι) (sY := sX) rfl hle') p) := by
            intro W₁ hW hle'; subst hW
            exact deRhamMap_openImmersion_bijective sX V (CovX.inter α) hleV p
          exact haux (CovV.inter α) hEq _
        have hkerX_zero : ∀ (a : (KComplex.ker φX).obj (Int.ofNat deg)) (p q : ℕ)
            (h : PLift (p + q = deg)) (α : Fin (q + 1) → Fin (m + 1)),
            (∀ k, α k ≠ Fin.last m) → a.1 p q h α = 0 := by
          intro a p q h α hall
          let α' : Fin (q + 1) → Fin m := fun k => (α k).castPred (hall k)
          have hα : Fin.castSucc ∘ α' = α := funext fun k => Fin.castSucc_castPred (α k) (hall k)
          have hker0 : φX.f (Int.ofNat deg) a.1 = 0 := a.2
          have h0 : φX.f (Int.ofNat deg) a.1 p q h α' = 0 :=
            congrFun (congrFun (congrFun (congrFun hker0 p) q) h) α'
          have ha'0 : a.1 p q h (Fin.castSucc ∘ α') = 0 :=
            (hbiX α' p).1 (h0.trans (map_zero _).symm)
          have htr : ∀ (γ₁ γ₂ : Fin (q + 1) → Fin (m + 1)), γ₁ = γ₂ →
              a.1 p q h γ₁ = 0 → a.1 p q h γ₂ = 0 := by
            intro γ₁ γ₂ hγ hzero; subst hγ; exact hzero
          exact htr _ _ hα ha'0
        have hkerV_zero : ∀ (b : (KComplex.ker φV).obj (Int.ofNat deg)) (p q : ℕ)
            (h : PLift (p + q = deg)) (α : Fin (q + 1) → Fin (m + 1)),
            (∀ k, α k ≠ Fin.last m) → b.1 p q h α = 0 := by
          intro b p q h α hall
          let α' : Fin (q + 1) → Fin m := fun k => (α k).castPred (hall k)
          have hα : Fin.castSucc ∘ α' = α := funext fun k => Fin.castSucc_castPred (α k) (hall k)
          have hker0 : φV.f (Int.ofNat deg) b.1 = 0 := b.2
          have h0 : φV.f (Int.ofNat deg) b.1 p q h α' = 0 :=
            congrFun (congrFun (congrFun (congrFun hker0 p) q) h) α'
          have hb'0 : b.1 p q h (Fin.castSucc ∘ α') = 0 :=
            (hbiV α' p).1 (h0.trans (map_zero _).symm)
          have htr : ∀ (γ₁ γ₂ : Fin (q + 1) → Fin (m + 1)), γ₁ = γ₂ →
              b.1 p q h γ₁ = 0 → b.1 p q h γ₂ = 0 := by
            intro γ₁ γ₂ hγ hzero; subst hγ; exact hzero
          exact htr _ _ hα hb'0
        constructor
        · intro a₁ a₂ hEq
          apply Subtype.ext; funext p q h α
          by_cases hhit : ∃ k, α k = Fin.last m
          · exact (hhit_bi α p hhit).1
              (congrFun (congrFun (congrFun (congrFun (congrArg Subtype.val hEq) p) q) h) α)
          · push Not at hhit
            rw [hkerX_zero a₁ p q h α hhit, hkerX_zero a₂ p q h α hhit]
        · intro b
          let a : (cechDeRhamComplex sX CovX).obj (Int.ofNat deg) := fun p q h α =>
            if hhit : ∃ k, α k = Fin.last m then
              (Equiv.ofBijective _ (hhit_bi α p hhit)).symm (b.1 p q h α)
            else 0
          have ha_ker : φX.f (Int.ofNat deg) a = 0 := by
            funext p q h α
            have hnhit : ¬ ∃ k, (Fin.castSucc ∘ α) k = Fin.last m := by
              rintro ⟨k, hk⟩; exact Fin.castSucc_ne_last (α k) hk
            have ha0 : a p q h (Fin.castSucc ∘ α) = 0 := dif_neg hnhit
            change deRhamMap (secPullback _ _) p (a p q h (Fin.castSucc ∘ α)) = 0
            rw [ha0, map_zero]
          refine ⟨⟨a, ha_ker⟩, Subtype.ext ?_⟩
          funext p q h α
          by_cases hhit : ∃ k, α k = Fin.last m
          · have ha1 : a p q h α = (Equiv.ofBijective _ (hhit_bi α p hhit)).symm (b.1 p q h α) :=
              dif_pos hhit
            change deRhamMap (secPullback _ _) p (a p q h α) = b.1 p q h α
            rw [ha1]
            exact (Equiv.ofBijective _ (hhit_bi α p hhit)).apply_symm_apply (b.1 p q h α)
          · have ha0 : a p q h α = 0 := dif_neg hhit
            change deRhamMap (secPullback _ _) p (a p q h α) = b.1 p q h α
            rw [ha0, map_zero]
            push Not at hhit
            exact (hkerV_zero b p q h α hhit).symm
    intro d
    constructor
    · intro x₁ x₂ hEq
      rw [← sub_eq_zero] at hEq ⊢; rw [← map_sub] at hEq
      generalize hxdef : x₁ - x₂ = x at hEq ⊢
      induction x using Submodule.Quotient.induction_on with | H x =>
      change Submodule.Quotient.mk (p := (KComplex.ker φV).boundariesInCycles d)
        (⟨kerMap.f d x.1, by
          change (KComplex.ker φV).d d (kerMap.f d x.1) = 0
          rw [kerMap.comm_apply d x.1, x.2, map_zero]⟩ : (KComplex.ker φV).cycles d) = 0 at hEq
      rw [Submodule.Quotient.mk_eq_zero] at hEq
      obtain ⟨y, hy⟩ : kerMap.f d x.1 ∈ (KComplex.ker φV).boundaries d := hEq
      obtain ⟨u, hu⟩ := (hbij_f (d - 1)).2 y
      change Submodule.Quotient.mk x = 0
      rw [Submodule.Quotient.mk_eq_zero]
      refine ⟨u, (hbij_f d).1 ?_⟩
      rw [← kerMap.comm_dEq (sub_add_cancel d 1) u, hu, hy]; rfl
    · intro ycls
      induction ycls using Submodule.Quotient.induction_on with | H y =>
      obtain ⟨x, hx⟩ := (hbij_f d).2 y.1
      have hdx : (KComplex.ker φX).d d x = 0 := (hbij_f (d + 1)).1 (by
        rw [← kerMap.comm_apply d x, hx, y.2, map_zero])
      refine ⟨(KComplex.ker φX).mkH d x hdx, ?_⟩
      change Submodule.Quotient.mk _ = Submodule.Quotient.mk _
      congr 1; exact Subtype.ext hx
  -- 2-out-of-3 on `(kerToFib φV) ∘ kerMap = Q₀.map ∘ (kerToFib φX)`:
  have hsq_ker : (KComplex.kerToFib φV).comp kerMap = (Q₀.map sX).comp (KComplex.kerToFib φX) := by
    apply KChainMap.ext; intro d
    refine LinearMap.ext fun a => Prod.ext rfl (by
      change (0 : (cechDeRhamComplex ((U ⊓ V).ι ≫ sX) Q₀.CovUV).obj (d - 1)) = pUV.f (d - 1) 0
      exact (map_zero _).symm)
  have hqX := KComplex.kerToFib_isQuasiIso φX hsurjX
  have hqV := KComplex.kerToFib_isQuasiIso φV hsurjV
  intro d
  have hcomp : (Q₀.map sX).mapH d ∘ (KComplex.kerToFib φX).mapH d =
      (KComplex.kerToFib φV).mapH d ∘ kerMap.mapH d :=
    congrArg DFunLike.coe ((KChainMap.mapH_comp (Q₀.map sX) (KComplex.kerToFib φX) d).symm.trans
      ((congrArg (fun φ => φ.mapH d) hsq_ker.symm).trans
        (KChainMap.mapH_comp (KComplex.kerToFib φV) kerMap d)))
  exact (Function.Bijective.of_comp_iff _ (hqX d)).mp (hcomp ▸ (hqV d).comp (hkerMap_qis d))

end ExcisionAffineProof

end HodgeComputer.CechDeRham

end

open CategoryTheory AlgebraicGeometry Opposite TopologicalSpace HodgeComputer.CechDeRham

universe u

theorem solution {K : Type u} [CommRing K] {X : Scheme.{u}} [X.IsSeparated]
    (sX : X ⟶ Spec (CommRingCat.of K)) {U V : X.Opens}
    (hV : IsAffineOpen V) (hUV : U ⊔ V = ⊤) (Q : ExcisionCoverQuad U V) :
    (Q.map sX).IsQuasiIso :=
  HodgeComputer.CechDeRham.ExcisionCoverQuad.isQuasiIso_of_isAffineOpen sX hV hUV Q
