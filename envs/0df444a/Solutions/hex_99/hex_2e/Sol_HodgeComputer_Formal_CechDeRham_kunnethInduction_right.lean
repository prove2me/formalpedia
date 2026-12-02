-- Prove2me | solution 1 for HodgeComputer.Formal.CechDeRham.kunnethInduction_right
-- status  : ACCEPTED   (prove)
-- author  : @benediamond
-- created : 2026-12-02T18:27:38.612148+00:00
-- url     : https://prove2.me/submissions/7dcd668e-bead-401b-84a2-467fbc5d33d5

import Definitions.hex_9b.hex_f2.Def_HodgeComputerFormal_CechDeRham_KunnethInduction
import Definitions.hex_a5.hex_b7.Def_HodgeComputerFormal_CechDeRham_KunnethMayerVietorisAPI
import Definitions.hex_26.hex_59.Def_HodgeComputerFormal_CechDeRham_SupportExcisionAPI

set_option autoImplicit false

noncomputable section

open CategoryTheory AlgebraicGeometry Opposite TopologicalSpace Limits TensorProduct

namespace HodgeComputer.CechDeRham

universe u

variable {K : Type u} [Field K]

section CoverInvariance

variable {X Y P : Scheme.{u}} [X.IsSeparated] [Y.IsSeparated] [P.IsSeparated]
  {sX : X ⟶ Spec (CommRingCat.of K)} {sY : Y ⟶ Spec (CommRingCat.of K)}
  {sP : P ⟶ Spec (CommRingCat.of K)}

/-- Refinement invariance of `(kunnethChainMap D U V).IsQuasiIso`: if `U'` refines `U` and `V'`
refines `V`, then `kunnethChainMap D U V` is a quasi-iso iff `kunnethChainMap D U' V'` is. -/
lemma kunnethChainMap_isQuasiIso_iff_refinement (D : KProdData sX sY sP)
    (U U' : FinAffineCover X) (V V' : FinAffineCover Y)
    (ρU : Fin U'.m → Fin U.m) (hρU : ∀ i, U'.open_ i ≤ U.open_ (ρU i))
    (ρV : Fin V'.m → Fin V.m) (hρV : ∀ j, V'.open_ j ≤ V.open_ (ρV j)) :
    (kunnethChainMap D U V).IsQuasiIso ↔ (kunnethChainMap D U' V').IsQuasiIso := by
  have hnat := kunnethChainMap_natural (KProdHom.id D) U' U V' V ρU hρU ρV hρV
  have hP : (pullbackChainMap (KProdHom.id D).hP (D.cover U' V') (D.cover U V) (prodIdx ρU ρV)
      ((KProdHom.id D).cover_le U' U V' V ρU hρU ρV hρV)).IsQuasiIso :=
    refinementMap_isQuasiIso sP (D.cover U V) (D.cover U' V') (prodIdx ρU ρV)
      ((KProdHom.id D).cover_le U' U V' V ρU hρU ρV hρV)
  have hXY : (tensorChainMap (pullbackChainMap (KProdHom.id D).hX U' U ρU hρU)
      (pullbackChainMap (KProdHom.id D).hY V' V ρV hρV)).IsQuasiIso :=
    tensorChainMap_isQuasiIso
      (cechDeRhamComplex_isNatSupported sX U) (cechDeRhamComplex_isNatSupported sY V)
      (cechDeRhamComplex_isNatSupported sX U') (cechDeRhamComplex_isNatSupported sY V')
      (refinementMap_isQuasiIso sX U U' ρU hρU) (refinementMap_isQuasiIso sY V V' ρV hρV)
  constructor
  · intro h
    have hcomp : ((pullbackChainMap (KProdHom.id D).hP (D.cover U' V') (D.cover U V)
        (prodIdx ρU ρV) _).comp (kunnethChainMap D U V)).IsQuasiIso := hP.comp h
    rw [hnat] at hcomp
    exact KChainMap.isQuasiIso_of_comp_right hcomp hXY
  · intro h
    have hcomp : ((kunnethChainMap D U' V').comp
        (tensorChainMap (pullbackChainMap (KProdHom.id D).hX U' U ρU hρU)
          (pullbackChainMap (KProdHom.id D).hY V' V ρV hρV))).IsQuasiIso := h.comp hXY
    rw [← hnat] at hcomp
    exact KChainMap.isQuasiIso_of_comp_left hcomp hP

/-- Cover independence of `(kunnethChainMap D U V).IsQuasiIso` for ANY covers `U₁, U₂` of `X`
and `V₁, V₂` of `Y`. -/
lemma kunnethChainMap_isQuasiIso_iff (D : KProdData sX sY sP)
    (U₁ U₂ : FinAffineCover X) (V₁ V₂ : FinAffineCover Y) :
    (kunnethChainMap D U₁ V₁).IsQuasiIso ↔ (kunnethChainMap D U₂ V₂).IsQuasiIso := by
  let U₁₂ := U₁.interCover U₂
  let V₁₂ := V₁.interCover V₂
  have h1 := kunnethChainMap_isQuasiIso_iff_refinement D U₁ U₁₂ V₁ V₁₂
    (U₁.interCoverLeft U₂) (U₁.interCoverLeft_le U₂)
    (V₁.interCoverLeft V₂) (V₁.interCoverLeft_le V₂)
  have h2 := kunnethChainMap_isQuasiIso_iff_refinement D U₂ U₁₂ V₂ V₁₂
    (U₁.interCoverRight U₂) (U₁.interCoverRight_le U₂)
    (V₁.interCoverRight V₂) (V₁.interCoverRight_le V₂)
  exact h1.trans h2.symm

end CoverInvariance

section AffineSmallCovers

/-- A scheme admitting a `0`-open affine cover is empty, hence affine. -/
lemma isAffine_of_cover_zero {X : Scheme.{u}} (U : FinAffineCover X) (hm : U.m = 0) :
    IsAffine X := by
  have htop : (⊤ : X.Opens) = ⊥ := by
    rw [← U.covers]
    refine Opens.ext (Set.ext fun x => ?_)
    change x ∈ ⨆ i : Fin U.m, U.open_ i ↔ False
    simp only [Opens.mem_iSup, iff_false, not_exists]
    intro i; exact Fin.elim0 (hm ▸ i)
  have haff : IsAffineOpen (⊤ : X.Opens) := by rw [htop]; exact isAffineOpen_bot X
  have : IsAffine (⊤ : X.Opens) := haff
  exact IsAffine.of_isIso (Scheme.topIso X).inv

/-- A scheme admitting a `1`-open affine cover is affine. -/
lemma isAffine_of_cover_one {X : Scheme.{u}} (U : FinAffineCover X) (hm : U.m = 1) :
    IsAffine X := by
  let i0 : Fin U.m := ⟨0, by omega⟩
  have htop : (⊤ : X.Opens) = U.open_ i0 := by
    rw [← U.covers]
    refine le_antisymm ?_ (le_iSup U.open_ i0)
    refine iSup_le fun i => ?_
    have hi : i = i0 := Fin.ext (by omega)
    rw [hi]
  have haff : IsAffineOpen (⊤ : X.Opens) := by rw [htop]; exact U.isAffine i0
  have : IsAffine (⊤ : X.Opens) := haff
  exact IsAffine.of_isIso (Scheme.topIso X).inv

end AffineSmallCovers

section RightExcisionProof

variable {X Y P : Scheme.{u}} [X.IsSeparated] [Y.IsSeparated] [P.IsSeparated]
  {sX : X ⟶ Spec (CommRingCat.of K)} {sY : Y ⟶ Spec (CommRingCat.of K)}
  {sP : P ⟶ Spec (CommRingCat.of K)}

def prodExcisionQuadRight (D : KProdData sX sY sP) (U : FinAffineCover X)
    {V₁ V₂ : Y.Opens} (Q : ExcisionCoverQuad V₁ V₂) :
    ExcisionCoverQuad (D.π₂ ⁻¹ᵁ V₁) (D.π₂ ⁻¹ᵁ V₂) where
  CovX := D.cover U Q.CovX
  CovU := (D.restrictRight V₁).cover U Q.CovU
  CovV := (D.restrictRight V₂).cover U Q.CovV
  CovUV := (D.restrictRight (V₁ ⊓ V₂)).cover U Q.CovUV
  ρX := prodIdx id Q.ρX
  hρX := (KProdHom.ofRestrictRight D V₁).cover_le U U Q.CovU Q.CovX id (fun _ => le_refl _) Q.ρX Q.hρX
  ρV := prodIdx id Q.ρV
  hρV := (KProdHom.ofRestrictRightLE D (inf_le_right : V₁ ⊓ V₂ ≤ V₂)).cover_le U U Q.CovUV Q.CovV
    id (fun _ => le_refl _) Q.ρV Q.hρV
  πV := prodIdx id Q.πV
  hπV := (KProdHom.ofRestrictRight D V₂).cover_le U U Q.CovV Q.CovX id (fun _ => le_refl _) Q.πV Q.hπV
  πUV := prodIdx id Q.πUV
  hπUV := (KProdHom.ofRestrictRightLE D (inf_le_left : V₁ ⊓ V₂ ≤ V₁)).cover_le U U Q.CovUV Q.CovU
    id (fun _ => le_refl _) Q.πUV Q.hπUV
  hidx := by
    funext k
    change prodIdx id Q.πV (prodIdx id Q.ρV k) = prodIdx id Q.ρX (prodIdx id Q.πUV k)
    simp only [prodIdx, KProdData.coverFst, KProdData.coverSnd, Equiv.symm_apply_apply, id_eq]
    exact congrArg finProdFinEquiv (Prod.ext rfl (congrFun Q.hidx (finProdFinEquiv.symm k).2))

omit [X.IsSeparated] in
/-- **Right Mayer–Vietoris step for Künneth:** if `V₁ ⊔ V₂ = ⊤` on `Y` and `kunnethChainMap` is a
quasi-iso on `V₁`, `V₂`, and `V₁ ⊓ V₂` (against `U` on `X`), then it is a quasi-iso on `Y`. -/
theorem kunnethChainMap_isQuasiIso_of_excision_right (D : KProdData sX sY sP)
    (U : FinAffineCover X) {V₁ V₂ : Y.Opens} (hV : V₁ ⊔ V₂ = ⊤) (Q : ExcisionCoverQuad V₁ V₂)
    (h1 : (kunnethChainMap (D.restrictRight V₁) U Q.CovU).IsQuasiIso)
    (h2 : (kunnethChainMap (D.restrictRight V₂) U Q.CovV).IsQuasiIso)
    (h12 : (kunnethChainMap (D.restrictRight (V₁ ⊓ V₂)) U Q.CovUV).IsQuasiIso) :
    (kunnethChainMap D U Q.CovX).IsQuasiIso := by
  let QP := prodExcisionQuadRight D U Q
  have hV_P : (D.π₂ ⁻¹ᵁ V₁) ⊔ (D.π₂ ⁻¹ᵁ V₂) = ⊤ := by
    apply Opens.ext; ext x
    change D.π₂ x ∈ V₁ ∨ D.π₂ x ∈ V₂ ↔ True
    have hx : D.π₂ x ∈ V₁ ⊔ V₂ := by rw [hV]; trivial
    simpa [Opens.mem_sup] using hx
  have hexY := Q.isQuasiIso_of_sup_eq_top sY hV
  have hexP := QP.isQuasiIso_of_sup_eq_top sP hV_P
  let rY := pullbackChainMap (f := V₁.ι) (sY := sY) rfl Q.CovU Q.CovX Q.ρX Q.hρX
  let sY_V := pullbackChainMap (f := V₂.ι) (sY := sY) rfl Q.CovV Q.CovX Q.πV Q.hπV
  let rY' := pullbackChainMap (f := Y.homOfLE (inf_le_right : V₁ ⊓ V₂ ≤ V₂)) (sY := V₂.ι ≫ sY)
    (by rw [← Category.assoc, Scheme.homOfLE_ι]) Q.CovUV Q.CovV Q.ρV Q.hρV
  let sY₁ := pullbackChainMap (f := Y.homOfLE (inf_le_left : V₁ ⊓ V₂ ≤ V₁)) (sY := V₁.ι ≫ sY)
    (by rw [← Category.assoc, Scheme.homOfLE_ι]) Q.CovUV Q.CovU Q.πUV Q.hπUV
  have hsqY : rY'.comp sY_V = sY₁.comp rY := Q.comm_sq sY
  have hsqA : (tensorChainMap (KChainMap.id (cechDeRhamComplex sX U)) rY').comp
      (tensorChainMap (KChainMap.id (cechDeRhamComplex sX U)) sY_V) =
      (tensorChainMap (KChainMap.id (cechDeRhamComplex sX U)) sY₁).comp
        (tensorChainMap (KChainMap.id (cechDeRhamComplex sX U)) rY) := by
    rw [← tensorChainMap_comp, ← tensorChainMap_comp, hsqY]
  have hexA := tensor_excision_right (C := cechDeRhamComplex sX U) hsqY
    (cechDeRhamComplex_isNatSupported sY Q.CovX)
    (cechDeRhamComplex_isNatSupported (V₁.ι ≫ sY) Q.CovU)
    (cechDeRhamComplex_isNatSupported (V₂.ι ≫ sY) Q.CovV)
    (cechDeRhamComplex_isNatSupported ((V₁ ⊓ V₂).ι ≫ sY) Q.CovUV)
    (cechDeRhamComplex_isNatSupported sX U) hsqA hexY
  have hnat_id : ∀ {A' B' P' Q' : Scheme.{u}} {sA' : A' ⟶ Spec (CommRingCat.of K)}
      {sB' : B' ⟶ Spec (CommRingCat.of K)} {sP' : P' ⟶ Spec (CommRingCat.of K)}
      {sQ' : Q' ⟶ Spec (CommRingCat.of K)}
      {D₁' : KProdData sX sA' sP'} {D₂' : KProdData sX sB' sQ'}
      (F : KProdHom D₁' D₂') (hFX : F.fX = 𝟙 X)
      (CA : FinAffineCover A') (CB : FinAffineCover B')
      (ρ : Fin CA.m → Fin CB.m) (hρ : ∀ i, CA.open_ i ≤ F.fY ⁻¹ᵁ CB.open_ (ρ i)),
      (pullbackChainMap F.hP (D₁'.cover U CA) (D₂'.cover U CB) (prodIdx id ρ)
        (F.cover_le U U CA CB id (by intro j; rw [hFX]; exact le_refl _) ρ hρ)).comp
        (kunnethChainMap D₂' U CB) =
      (kunnethChainMap D₁' U CA).comp
        (tensorChainMap (KChainMap.id (cechDeRhamComplex sX U))
          (pullbackChainMap F.hY CA CB ρ hρ)) := by
    intro A' B' P' Q' sA' sB' sP' sQ' D₁' D₂' F hFX CA CB ρ hρ
    have hn := kunnethChainMap_natural F U U CA CB id (by intro j; rw [hFX]; exact le_refl _) ρ hρ
    have hid : pullbackChainMap F.hX U U id (by intro j; rw [hFX]; exact le_refl _) =
        KChainMap.id (cechDeRhamComplex sX U) := by
      have h1 := pullbackChainMap_congr hFX F.hX (Category.id_comp sX) U U rfl
        (by intro j; rw [hFX]; exact le_refl _) (fun _ => le_refl _)
      exact h1.trans (refinementMap_id sX U)
    rw [hid] at hn
    exact hn
  exact KChainMap.isQuasiIso_of_mv hsqA (QP.comm_sq sP)
    (kunnethChainMap D U Q.CovX)
    (kunnethChainMap (D.restrictRight V₁) U Q.CovU)
    (kunnethChainMap (D.restrictRight V₂) U Q.CovV)
    (kunnethChainMap (D.restrictRight (V₁ ⊓ V₂)) U Q.CovUV)
    (hnat_id (KProdHom.ofRestrictRight D V₁) rfl Q.CovU Q.CovX Q.ρX Q.hρX)
    (hnat_id (KProdHom.ofRestrictRight D V₂) rfl Q.CovV Q.CovX Q.πV Q.hπV)
    (hnat_id (KProdHom.ofRestrictRightLE D inf_le_right) rfl Q.CovUV Q.CovV Q.ρV Q.hρV)
    (hnat_id (KProdHom.ofRestrictRightLE D inf_le_left) rfl Q.CovUV Q.CovU Q.πUV Q.hπUV)
    hexA hexP h1 h2 h12

/-- **Right induction on `V.m` for affine `X`:** `kunnethChainMap D U V` is a quasi-iso whenever
`X` is affine and `Y` is any separated `K`-scheme with finite affine cover `V`. -/
theorem kunnethChainMap_isQuasiIso_affine_left
    {X : Scheme.{u}} [X.IsSeparated] [IsAffine X] {sX : X ⟶ Spec (CommRingCat.of K)}
    (U : FinAffineCover X) :
    ∀ (n : ℕ) {Y P : Scheme.{u}} [Y.IsSeparated] [P.IsSeparated]
      {sY : Y ⟶ Spec (CommRingCat.of K)} {sP : P ⟶ Spec (CommRingCat.of K)}
      (D : KProdData sX sY sP) (V : FinAffineCover Y),
      V.m = n → (kunnethChainMap D U V).IsQuasiIso := by
  intro n
  induction n with
  | zero =>
    intro Y P _ _ sY sP D V hm
    have : IsAffine Y := isAffine_of_cover_zero V hm
    exact kunnethChainMap_isQuasiIso_affine D U V
  | succ m ih =>
    intro Y P _ _ sY sP D V hm
    cases m with
    | zero =>
      have : IsAffine Y := isAffine_of_cover_one V hm
      exact kunnethChainMap_isQuasiIso_affine D U V
    | succ m' =>
      let V₁ : Y.Opens := ⨆ i : Fin (m' + 1), V.open_ (Fin.cast (by omega) i.castSucc)
      let V₂ : Y.Opens := V.open_ (Fin.cast (by omega) (Fin.last (m' + 1)))
      have hV₂_aff : IsAffineOpen V₂ := V.isAffine _
      have hV : V₁ ⊔ V₂ = ⊤ := by
        rw [← V.covers]
        refine le_antisymm (by rw [V.covers]; exact le_top) (iSup_le fun i => ?_)
        have hi : i = Fin.cast (by omega) (Fin.cast (by omega) i : Fin (m' + 1 + 1)) := by
          ext; rfl
        rw [hi]
        generalize (Fin.cast (by omega) i : Fin (m' + 1 + 1)) = j
        refine Fin.lastCases ?_ (fun k => ?_) j
        · exact le_sup_right
        · exact (le_iSup (fun k : Fin (m' + 1) => V.open_ (Fin.cast (by omega) k.castSucc)) k).trans
            le_sup_left
      let CovV₁ : FinAffineCover V₁.toScheme := FinAffineCover.ofOpensFamily
        (fun i : Fin (m' + 1) => V.open_ (Fin.cast (by omega) i.castSucc))
        (fun i => le_iSup (fun j : Fin (m' + 1) => V.open_ (Fin.cast (by omega) j.castSucc)) i)
        (fun i => V.isAffine _) rfl
      let CovV₂ : FinAffineCover V₂.toScheme := FinAffineCover.ofIsAffineOpen hV₂_aff
      let CovV₁₂ : FinAffineCover (V₁ ⊓ V₂).toScheme := FinAffineCover.ofOpensFamily
        (fun i : Fin (m' + 1) => V.open_ (Fin.cast (by omega) i.castSucc) ⊓ V₂)
        (fun i => le_inf (inf_le_left.trans
          (le_iSup (fun j : Fin (m' + 1) => V.open_ (Fin.cast (by omega) j.castSucc)) i)) inf_le_right)
        (fun i => (V.isAffine _).inf hV₂_aff)
        (by
          apply Opens.ext; ext x
          change x ∈ ⨆ i : Fin (m' + 1), V.open_ (Fin.cast (by omega) i.castSucc) ⊓ V₂ ↔
            x ∈ V₁ ⊓ V₂
          simp only [V₁, Opens.mem_iSup, Opens.mem_inf]
          exact ⟨fun ⟨i, h1, h2⟩ => ⟨⟨i, h1⟩, h2⟩, fun ⟨⟨i, h1⟩, h2⟩ => ⟨i, h1, h2⟩⟩)
      let Q := ExcisionCoverQuad.ofCovers hV CovV₁ CovV₂
      have h1 : (kunnethChainMap (D.restrictRight V₁) U Q.CovU).IsQuasiIso :=
        (kunnethChainMap_isQuasiIso_iff (D.restrictRight V₁) U U CovV₁ Q.CovU).mp
          (ih (D.restrictRight V₁) CovV₁ rfl)
      have : IsAffine V₂.toScheme := hV₂_aff
      have h2 : (kunnethChainMap (D.restrictRight V₂) U Q.CovV).IsQuasiIso :=
        kunnethChainMap_isQuasiIso_affine (D.restrictRight V₂) U Q.CovV
      have h12 : (kunnethChainMap (D.restrictRight (V₁ ⊓ V₂)) U Q.CovUV).IsQuasiIso :=
        (kunnethChainMap_isQuasiIso_iff (D.restrictRight (V₁ ⊓ V₂)) U U CovV₁₂ Q.CovUV).mp
          (ih (D.restrictRight (V₁ ⊓ V₂)) CovV₁₂ rfl)
      exact (kunnethChainMap_isQuasiIso_iff D U U Q.CovX V).mp
        (kunnethChainMap_isQuasiIso_of_excision_right D U hV Q h1 h2 h12)

end RightExcisionProof

end HodgeComputer.CechDeRham

end

universe u

theorem solution : HodgeComputer.CechDeRham.KunnethInductionRightBundle.{u} where
  kunnethChainMap_isQuasiIso_iff := fun {_} _ {_ _ _ _ _ _ _ _ _} D U₁ U₂ V₁ V₂ =>
    HodgeComputer.CechDeRham.kunnethChainMap_isQuasiIso_iff.{u} D U₁ U₂ V₁ V₂
  isAffine_of_cover_zero := fun {_} U hm =>
    HodgeComputer.CechDeRham.isAffine_of_cover_zero.{u} U hm
  isAffine_of_cover_one := fun {_} U hm =>
    HodgeComputer.CechDeRham.isAffine_of_cover_one.{u} U hm
  kunnethChainMap_isQuasiIso_affine_left := fun {_} _ {_ _ _ _} U n {_ _ _ _ _ _} D V hm =>
    HodgeComputer.CechDeRham.kunnethChainMap_isQuasiIso_affine_left.{u} U n D V hm
