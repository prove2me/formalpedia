-- Prove2me | solution 1 for HodgeComputer.Formal.CechDeRham.kunneth_laws
-- status  : ACCEPTED   (prove)
-- author  : @benediamond
-- created : 2026-12-02T18:34:16.477686+00:00
-- url     : https://prove2.me/submissions/544b29ba-2e30-4f82-abb9-4da393c9fbf0

import Definitions.hex_03.hex_0a.Def_HodgeComputerFormal_CechDeRham_Kunneth

set_option autoImplicit false

noncomputable section

open CategoryTheory AlgebraicGeometry Opposite TopologicalSpace Limits TensorProduct

namespace HodgeComputer.CechDeRham

universe u

section HdRLawsProof

variable {K : Type u} [Field K]
variable {X Y P : Scheme.{u}} {sX : X ⟶ Spec (CommRingCat.of K)}
  {sY : Y ⟶ Spec (CommRingCat.of K)} {sP : P ⟶ Spec (CommRingCat.of K)}
  [X.IsSeparated] [Y.IsSeparated] [P.IsSeparated]

lemma H_dR_kunnethMap_eq_choice (D : KProdData sX sY sP) (hX : Nonempty (FinAffineCover X))
    (hY : Nonempty (FinAffineCover Y)) (hP : Nonempty (FinAffineCover P)) (n : ℕ) :
    H_dR_kunnethMap D hX hY hP n =
      kunnethCoverMap D hX hY hP (Classical.choice hX) (Classical.choice hY) n := by
  have hX0 : ∀ (p : ℕ) (x : H_dR sX hX (Int.ofNat p)),
      (H_dR_equiv sX hX (Classical.choice hX) (Int.ofNat p)).symm x = x := fun p x => by
    rw [H_dR_equiv_choice]; rfl
  have hY0 : ∀ (q : ℕ) (y : H_dR sY hY (Int.ofNat q)),
      (H_dR_equiv sY hY (Classical.choice hY) (Int.ofNat q)).symm y = y := fun q y => by
    rw [H_dR_equiv_choice]; rfl
  have htot : ∀ z : HdRTensor sX hX sY hY n,
      totTensorMap (fun p => (H_dR_equiv sX hX (Classical.choice hX) (Int.ofNat p)).symm.toLinearMap)
        (fun q => (H_dR_equiv sY hY (Classical.choice hY) (Int.ofNat q)).symm.toLinearMap) n z =
        z := fun z => by
    funext p q h
    obtain ⟨v, hv⟩ : ∃ v : H_dR sX hX (Int.ofNat p) ⊗[K] H_dR sY hY (Int.ofNat q),
        v = z p q h := ⟨_, rfl⟩
    change TensorProduct.map
        (H_dR_equiv sX hX (Classical.choice hX) (Int.ofNat p)).symm.toLinearMap
        (H_dR_equiv sY hY (Classical.choice hY) (Int.ofNat q)).symm.toLinearMap (z p q h) = z p q h
    rw [← hv]; clear hv
    induction v using TensorProduct.inductionOn with
    | tmul a b =>
      rw [TensorProduct.map_tmul]
      change (H_dR_equiv sX hX (Classical.choice hX) (Int.ofNat p)).symm a ⊗ₜ[K]
          (H_dR_equiv sY hY (Classical.choice hY) (Int.ofNat q)).symm b = a ⊗ₜ[K] b
      rw [hX0 p a, hY0 q b]
      rfl
    | add v₁ v₂ h1 h2 =>
      rw [map_add, h1, h2]
      rfl
  refine LinearMap.ext fun z => ?_
  unfold H_dR_kunnethMap kunnethCoverMap
  simp only [LinearMap.comp_apply]
  rw [htot z]
  rfl

section Natural

variable {X' Y' P' : Scheme.{u}} {sX' : X' ⟶ Spec (CommRingCat.of K)}
  {sY' : Y' ⟶ Spec (CommRingCat.of K)} {sP' : P' ⟶ Spec (CommRingCat.of K)}
  [X'.IsSeparated] [Y'.IsSeparated] [P'.IsSeparated]

/-- Naturality of the cover-level Künneth maps under morphisms of product data. -/
theorem kunnethCoverMap_natural {D' : KProdData sX' sY' sP'} {D : KProdData sX sY sP}
    (F : KProdHom D' D) (hX' : Nonempty (FinAffineCover X')) (hY' : Nonempty (FinAffineCover Y'))
    (hP' : Nonempty (FinAffineCover P')) (hX : Nonempty (FinAffineCover X))
    (hY : Nonempty (FinAffineCover Y)) (hP : Nonempty (FinAffineCover P))
    (U' : FinAffineCover X') (U : FinAffineCover X)
    (V' : FinAffineCover Y') (V : FinAffineCover Y)
    (ρU : Fin U'.m → Fin U.m) (hρU : ∀ i, U'.open_ i ≤ F.fX ⁻¹ᵁ U.open_ (ρU i))
    (ρV : Fin V'.m → Fin V.m) (hρV : ∀ i, V'.open_ i ≤ F.fY ⁻¹ᵁ V.open_ (ρV i)) (n : ℕ) :
    H_dR_pullback F.hP hP' hP (Int.ofNat n) ∘ₗ kunnethCoverMap D hX hY hP U V n =
      kunnethCoverMap D' hX' hY' hP' U' V' n ∘ₗ
        totTensorMap (fun p => H_dR_pullback F.hX hX' hX (Int.ofNat p))
          (fun q => H_dR_pullback F.hY hY' hY (Int.ofNat q)) n := by
  rw [H_dR_pullback_eq_pullbackChainMap F.hP hP' hP (D'.cover U' V') (D.cover U V)
    (prodIdx ρU ρV) (F.cover_le U' U V' V ρU hρU ρV hρV)]
  have hXp : ∀ p : ℕ, (H_dR_equiv sX' hX' U' (Int.ofNat p)).symm.toLinearMap ∘ₗ
      H_dR_pullback F.hX hX' hX (Int.ofNat p) =
      (pullbackChainMap F.hX U' U ρU hρU).mapH (Int.ofNat p) ∘ₗ
        (H_dR_equiv sX hX U (Int.ofNat p)).symm.toLinearMap := by
    intro p
    rw [H_dR_pullback_eq_pullbackChainMap F.hX hX' hX U' U ρU hρU]
    refine LinearMap.ext fun x => ?_
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply]
  have hYp : ∀ q : ℕ, (H_dR_equiv sY' hY' V' (Int.ofNat q)).symm.toLinearMap ∘ₗ
      H_dR_pullback F.hY hY' hY (Int.ofNat q) =
      (pullbackChainMap F.hY V' V ρV hρV).mapH (Int.ofNat q) ∘ₗ
        (H_dR_equiv sY hY V (Int.ofNat q)).symm.toLinearMap := by
    intro q
    rw [H_dR_pullback_eq_pullbackChainMap F.hY hY' hY V' V ρV hρV]
    refine LinearMap.ext fun x => ?_
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply]
  have htot : totTensorMap (fun p => (H_dR_equiv sX' hX' U' (Int.ofNat p)).symm.toLinearMap)
        (fun q => (H_dR_equiv sY' hY' V' (Int.ofNat q)).symm.toLinearMap) n ∘ₗ
      totTensorMap (fun p => H_dR_pullback F.hX hX' hX (Int.ofNat p))
        (fun q => H_dR_pullback F.hY hY' hY (Int.ofNat q)) n =
      totTensorMap (fun p => (pullbackChainMap F.hX U' U ρU hρU).mapH (Int.ofNat p))
        (fun q => (pullbackChainMap F.hY V' V ρV hρV).mapH (Int.ofNat q)) n ∘ₗ
      totTensorMap (fun p => (H_dR_equiv sX hX U (Int.ofNat p)).symm.toLinearMap)
        (fun q => (H_dR_equiv sY hY V (Int.ofNat q)).symm.toLinearMap) n := by
    rw [totTensorMap_comp, totTensorMap_comp]
    simp only [hXp, hYp]
  have hnatH := congrArg (fun φ => φ.mapH (Int.ofNat n))
    (kunnethChainMap_natural F U' U V' V ρU hρU ρV hρV)
  rw [KChainMap.mapH_comp, KChainMap.mapH_comp] at hnatH
  refine LinearMap.ext fun z => ?_
  have hz := LinearMap.congr_fun htot z
  simp only [LinearMap.comp_apply] at hz
  unfold kunnethCoverMap
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply]
  rw [hz]
  let w := totTensorMap (fun p => (H_dR_equiv sX hX U (Int.ofNat p)).symm.toLinearMap)
    (fun q => (H_dR_equiv sY hY V (Int.ofNat q)).symm.toLinearMap) n z
  have h1 := LinearMap.congr_fun hnatH
    (kunnethAlgMap (cechDeRhamComplex sX U) (cechDeRhamComplex sY V)
      (cechDeRhamComplex_isNatSupported sX U) (cechDeRhamComplex_isNatSupported sY V) n w)
  simp only [LinearMap.comp_apply] at h1
  have h2 := kunnethAlgMap_natural
    (cechDeRhamComplex_isNatSupported sX U) (cechDeRhamComplex_isNatSupported sY V)
    (cechDeRhamComplex_isNatSupported sX' U') (cechDeRhamComplex_isNatSupported sY' V')
    (pullbackChainMap F.hX U' U ρU hρU) (pullbackChainMap F.hY V' V ρV hρV) n w
  exact congrArg (H_dR_equiv sP' hP' (D'.cover U' V') (Int.ofNat n))
    (h1.trans (congrArg ((kunnethChainMap D' U' V').mapH (Int.ofNat n)) h2))

/-- Cover independence for `kunnethCoverMap`: refining both covers does not change the map. -/
lemma kunnethCoverMap_refinement (D : KProdData sX sY sP) (hX : Nonempty (FinAffineCover X))
    (hY : Nonempty (FinAffineCover Y)) (hP : Nonempty (FinAffineCover P))
    (U' U : FinAffineCover X) (V' V : FinAffineCover Y)
    (ρU : Fin U'.m → Fin U.m) (hρU : ∀ i, U'.open_ i ≤ U.open_ (ρU i))
    (ρV : Fin V'.m → Fin V.m) (hρV : ∀ j, V'.open_ j ≤ V.open_ (ρV j)) (n : ℕ) :
    kunnethCoverMap D hX hY hP U V n = kunnethCoverMap D hX hY hP U' V' n := by
  have h := kunnethCoverMap_natural (KProdHom.id D) hX hY hP hX hY hP U' U V' V
    ρU hρU ρV hρV n
  have hP0 : H_dR_pullback (KProdHom.id D).hP hP hP (Int.ofNat n) = LinearMap.id :=
    H_dR_pullback_id sP hP (Int.ofNat n)
  have hX0 : ∀ p : ℕ, H_dR_pullback (KProdHom.id D).hX hX hX (Int.ofNat p) = LinearMap.id :=
    fun p => H_dR_pullback_id sX hX (Int.ofNat p)
  have hY0 : ∀ q : ℕ, H_dR_pullback (KProdHom.id D).hY hY hY (Int.ofNat q) = LinearMap.id :=
    fun q => H_dR_pullback_id sY hY (Int.ofNat q)
  rw [hP0, LinearMap.id_comp] at h
  simp only [hX0, hY0, totTensorMap_id, LinearMap.comp_id] at h
  exact h

/-- Cover independence of `kunnethCoverMap` for any two pairs of finite affine covers. -/
theorem kunnethCoverMap_eq (D : KProdData sX sY sP) (hX : Nonempty (FinAffineCover X))
    (hY : Nonempty (FinAffineCover Y)) (hP : Nonempty (FinAffineCover P))
    (U₁ U₂ : FinAffineCover X) (V₁ V₂ : FinAffineCover Y) (n : ℕ) :
    kunnethCoverMap D hX hY hP U₁ V₁ n = kunnethCoverMap D hX hY hP U₂ V₂ n :=
  (kunnethCoverMap_refinement D hX hY hP (U₁.interCover U₂) U₁ (V₁.interCover V₂) V₁
    (U₁.interCoverLeft U₂) (U₁.interCoverLeft_le U₂)
    (V₁.interCoverLeft V₂) (V₁.interCoverLeft_le V₂) n).trans
  (kunnethCoverMap_refinement D hX hY hP (U₁.interCover U₂) U₂ (V₁.interCover V₂) V₂
    (U₁.interCoverRight U₂) (U₁.interCoverRight_le U₂)
    (V₁.interCoverRight V₂) (V₁.interCoverRight_le V₂) n).symm

/-- **Cover independence of the canonical Künneth map:** `H_dR_kunnethMap` equals the map
computed with ANY finite affine covers `U` of `X` and `V` of `Y`, transported by `H_dR_equiv`. -/
theorem H_dR_kunnethMap_eq_cover (D : KProdData sX sY sP) (hX : Nonempty (FinAffineCover X))
    (hY : Nonempty (FinAffineCover Y)) (hP : Nonempty (FinAffineCover P))
    (U : FinAffineCover X) (V : FinAffineCover Y) (n : ℕ) :
    H_dR_kunnethMap D hX hY hP n =
      (H_dR_equiv sP hP (D.cover U V) (Int.ofNat n)).toLinearMap ∘ₗ
        (kunnethChainMap D U V).mapH (Int.ofNat n) ∘ₗ
        kunnethAlgMap (cechDeRhamComplex sX U) (cechDeRhamComplex sY V)
          (cechDeRhamComplex_isNatSupported sX U) (cechDeRhamComplex_isNatSupported sY V) n ∘ₗ
        totTensorMap (fun p => (H_dR_equiv sX hX U (Int.ofNat p)).symm.toLinearMap)
          (fun q => (H_dR_equiv sY hY V (Int.ofNat q)).symm.toLinearMap) n :=
  (H_dR_kunnethMap_eq_choice D hX hY hP n).trans
    (kunnethCoverMap_eq D hX hY hP (Classical.choice hX) U (Classical.choice hY) V n)

lemma H_dR_kunnethMap_eq_cover_apply (D : KProdData sX sY sP) (hX : Nonempty (FinAffineCover X))
    (hY : Nonempty (FinAffineCover Y)) (hP : Nonempty (FinAffineCover P))
    (U : FinAffineCover X) (V : FinAffineCover Y) (n : ℕ) (z : HdRTensor sX hX sY hY n) :
    H_dR_kunnethMap D hX hY hP n z =
      H_dR_equiv sP hP (D.cover U V) (Int.ofNat n)
        ((kunnethChainMap D U V).mapH (Int.ofNat n)
          (kunnethAlgMap (cechDeRhamComplex sX U) (cechDeRhamComplex sY V)
            (cechDeRhamComplex_isNatSupported sX U) (cechDeRhamComplex_isNatSupported sY V) n
            (fun p q h => TensorProduct.map
              (H_dR_equiv sX hX U (Int.ofNat p)).symm.toLinearMap
              (H_dR_equiv sY hY V (Int.ofNat q)).symm.toLinearMap (z p q h)))) :=
  LinearMap.congr_fun (H_dR_kunnethMap_eq_cover D hX hY hP U V n) z

/-- **Naturality of the canonical Künneth map** under morphisms of product data `F : KProdHom D' D`. -/
theorem H_dR_kunnethMap_natural {D' : KProdData sX' sY' sP'} {D : KProdData sX sY sP}
    (F : KProdHom D' D) (hX' : Nonempty (FinAffineCover X')) (hY' : Nonempty (FinAffineCover Y'))
    (hP' : Nonempty (FinAffineCover P')) (hX : Nonempty (FinAffineCover X))
    (hY : Nonempty (FinAffineCover Y)) (hP : Nonempty (FinAffineCover P)) (n : ℕ) :
    H_dR_pullback F.hP hP' hP (Int.ofNat n) ∘ₗ H_dR_kunnethMap D hX hY hP n =
      H_dR_kunnethMap D' hX' hY' hP' n ∘ₗ
        totTensorMap (fun p => H_dR_pullback F.hX hX' hX (Int.ofNat p))
          (fun q => H_dR_pullback F.hY hY' hY (Int.ofNat q)) n := by
  let U := Classical.choice hX
  let V := Classical.choice hY
  obtain ⟨U', ρU, hρU⟩ := FinAffineCover.exists_refining_preimage hX' F.fX U
  obtain ⟨V', ρV, hρV⟩ := FinAffineCover.exists_refining_preimage hY' F.fY V
  rw [H_dR_kunnethMap_eq_cover D hX hY hP U V n,
    H_dR_kunnethMap_eq_cover D' hX' hY' hP' U' V' n]
  exact kunnethCoverMap_natural F hX' hY' hP' hX hY hP U' U V' V ρU hρU ρV hρV n

lemma H_dR_kunnethMap_natural_apply {D' : KProdData sX' sY' sP'} {D : KProdData sX sY sP}
    (F : KProdHom D' D) (hX' : Nonempty (FinAffineCover X')) (hY' : Nonempty (FinAffineCover Y'))
    (hP' : Nonempty (FinAffineCover P')) (hX : Nonempty (FinAffineCover X))
    (hY : Nonempty (FinAffineCover Y)) (hP : Nonempty (FinAffineCover P)) (n : ℕ)
    (z : HdRTensor sX hX sY hY n) :
    H_dR_pullback F.hP hP' hP (Int.ofNat n) (H_dR_kunnethMap D hX hY hP n z) =
      H_dR_kunnethMap D' hX' hY' hP' n
        (fun p q h => TensorProduct.map
          (H_dR_pullback F.hX hX' hX (Int.ofNat p))
          (H_dR_pullback F.hY hY' hY (Int.ofNat q)) (z p q h)) :=
  LinearMap.congr_fun (H_dR_kunnethMap_natural F hX' hY' hP' hX hY hP n) z

end Natural

end HdRLawsProof

end HodgeComputer.CechDeRham

end

universe u

theorem solution : HodgeComputer.CechDeRham.KunnethLawsBundle.{u} where
  H_dR_kunnethMap_eq_choice := fun {_} _ {_ _ _ _ _ _ _ _ _} D hX hY hP n =>
    HodgeComputer.CechDeRham.H_dR_kunnethMap_eq_choice.{u} D hX hY hP n
  kunnethCoverMap_natural := fun {_} _ {_ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _} F hX' hY' hP' hX hY hP U' U V' V ρU hρU ρV hρV n =>
    HodgeComputer.CechDeRham.kunnethCoverMap_natural.{u} F hX' hY' hP' hX hY hP U' U V' V ρU hρU ρV hρV n
  kunnethCoverMap_eq := fun {_} _ {_ _ _ _ _ _ _ _ _} D hX hY hP U₁ U₂ V₁ V₂ n =>
    HodgeComputer.CechDeRham.kunnethCoverMap_eq.{u} D hX hY hP U₁ U₂ V₁ V₂ n
  H_dR_kunnethMap_eq_cover := fun {_} _ {_ _ _ _ _ _ _ _ _} D hX hY hP U V n =>
    HodgeComputer.CechDeRham.H_dR_kunnethMap_eq_cover.{u} D hX hY hP U V n
  H_dR_kunnethMap_natural := fun {_} _ {_ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _} F hX' hY' hP' hX hY hP n =>
    HodgeComputer.CechDeRham.H_dR_kunnethMap_natural.{u} F hX' hY' hP' hX hY hP n
