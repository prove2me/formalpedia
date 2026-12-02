-- Prove2me | solution 1 for HodgeComputer.FourPlusTwoResidual.Proof.gysinClass_tkChart_overlap
-- status  : ACCEPTED   (prove)
-- author  : @benediamond
-- created : 2026-12-02T18:26:30.62039+00:00
-- url     : https://prove2.me/submissions/d4894408-15d9-4de1-99f1-1de34734fc89

import Definitions.hex_60.hex_71.Def_HodgeComputerFPT_GysinClass_Charts

set_option autoImplicit false

noncomputable section

open CategoryTheory AlgebraicGeometry Opposite TopologicalSpace Limits
open HodgeComputer.CechDeRham FptNormContactSeed FptNormContactMap FptCech

namespace FptGysinClass

private lemma tkChartSecEquiv_symm_apply (k : Fin 4) (a : TKChartRing k)
    (hle : ⊤ ≤ (Proj.awayι TKGrad (CyclicGradRing.ofBase (H := FptSymbols.genericH) (MvPolynomial.X k))
      (ofBase_X_mem_TKGrad k) Nat.zero_lt_one) ⁻¹ᵁ tkOpen4 k) :
    (Scheme.ΓSpecIso (CommRingCat.of (TKChartRing k))).hom.hom
      (((Proj.awayι TKGrad (CyclicGradRing.ofBase (H := FptSymbols.genericH) (MvPolynomial.X k))
        (ofBase_X_mem_TKGrad k) Nat.zero_lt_one).appLE (tkOpen4 k) ⊤ hle).hom (tkChartSecEquiv k a)) = a := by
  change (tkChartSecEquiv k).symm (tkChartSecEquiv k a) = a
  exact (tkChartSecEquiv k).symm_apply_apply a

private lemma specMap_comp_appLE_apply {R S : CommRingCat.{0}} (f : R ⟶ S)
    {X : Scheme.{0}} (ι : Spec R ⟶ X) (ι' : Spec S ⟶ X) (hmap : ι' = Spec.map f ≫ ι)
    {U V : X.Opens} (hVU : V ≤ U)
    (hle : ⊤ ≤ ι ⁻¹ᵁ U) (hle' : ⊤ ≤ ι' ⁻¹ᵁ V)
    (s : Γ(X, U)) (a : R)
    (hinv : (Scheme.ΓSpecIso R).hom.hom ((ι.appLE U ⊤ hle).hom s) = a) :
    (Scheme.ΓSpecIso S).hom.hom
      ((ι'.appLE V ⊤ hle').hom ((X.presheaf.map (homOfLE hVU).op).hom s)) = f.hom a := by
  have hcomp := KunnethPullbackAux.appLE_appLE_apply (Spec.map f) ι U ⊤ ⊤ hle le_top s
  have hres_eq : (ι'.appLE V ⊤ hle').hom ((X.presheaf.map (homOfLE hVU).op).hom s) =
      (ι'.appLE U ⊤ (hle'.trans (ι'.preimage_mono hVU))).hom s := by
    change (X.presheaf.map (homOfLE hVU).op ≫ ι'.appLE V ⊤ hle').hom s = _
    rw [Scheme.Hom.map_appLE]
  have heq2 := KunnethPullbackAux.appLE_eq_of_eq hmap U ⊤ (hle'.trans (ι'.preimage_mono hVU))
  have h3 : (Spec.map f).appLE ⊤ ⊤ le_top = (Spec.map f).appTop :=
    Scheme.Hom.appLE_eq_app _
  rw [hres_eq, congrArg (fun m => m.hom s) heq2, ← hcomp, h3]
  have hnat : (Spec.map f).appTop ≫ (Scheme.ΓSpecIso S).hom =
      (Scheme.ΓSpecIso R).hom ≫ f := Scheme.ΓSpecIso_naturality f
  have h4 := congrArg (fun m => m.hom ((ι.appLE U ⊤ hle).hom s)) hnat
  exact h4.trans (congrArg f.hom hinv)

/-- Chart transition compatibility on `tkOpen4 k ⊓ tkOpen4 ℓ` in `T_K`:
`tkCoordAlg ℓ j` restricts to `tkCoordAlg ℓ k * tkCoordAlg k j`, and
`tkUAlg ℓ` restricts to `(tkCoordAlg ℓ k)^2 * tkUAlg k`, with `tkCoordAlg ℓ k * tkCoordAlg k ℓ = 1`. -/
lemma tkChart_overlap (k ℓ : Fin 4) :
    let W := tkOpen4 k ⊓ tkOpen4 ℓ
    let hk : W ≤ tkOpen4 k := inf_le_left
    let hℓ : W ≤ tkOpen4 ℓ := inf_le_right
    let resk := secRes sTK hk
    let resℓ := secRes sTK hℓ
    let L := resℓ (tkChartSecEquiv ℓ (tkCoordAlg ℓ k))
    let Linv := resk (tkChartSecEquiv k (tkCoordAlg k ℓ))
    L * Linv = 1 ∧
    (∀ j : Fin 4, resℓ (tkChartSecEquiv ℓ (tkCoordAlg ℓ j)) =
      L * resk (tkChartSecEquiv k (tkCoordAlg k j))) ∧
    resℓ (tkChartSecEquiv ℓ (tkUAlg ℓ)) =
      L ^ 2 * resk (tkChartSecEquiv k (tkUAlg k)) := by
  intro W hk hℓ resk resℓ L Linv
  let xk := CyclicGradRing.ofBase (H := FptSymbols.genericH) (MvPolynomial.X k)
  let xℓ := CyclicGradRing.ofBase (H := FptSymbols.genericH) (MvPolynomial.X ℓ)
  let ιk := Proj.awayι TKGrad xk (ofBase_X_mem_TKGrad k) Nat.zero_lt_one
  let ιℓ := Proj.awayι TKGrad xℓ (ofBase_X_mem_TKGrad ℓ) Nat.zero_lt_one
  let iso := Proj.pullbackAwayιIso TKGrad (ofBase_X_mem_TKGrad k) Nat.zero_lt_one
    (ofBase_X_mem_TKGrad ℓ) Nat.zero_lt_one rfl
  let Akl := HomogeneousLocalization.Away TKGrad (xk * xℓ)
  let ιkl : Spec (CommRingCat.of Akl) ⟶ T_K := iso.inv ≫ pullback.fst ιk ιℓ ≫ ιk
  have hrk : ιk.opensRange = tkOpen4 k :=
    Proj.opensRange_awayι TKGrad _ (ofBase_X_mem_TKGrad k) Nat.zero_lt_one
  have hrℓ : ιℓ.opensRange = tkOpen4 ℓ :=
    Proj.opensRange_awayι TKGrad _ (ofBase_X_mem_TKGrad ℓ) Nat.zero_lt_one
  have hιkl_eq : ιkl = iso.inv ≫ pullback.snd ιk ιℓ ≫ ιℓ := by
    dsimp only [ιkl]; rw [pullback.condition]
  have hιkl_range : ιkl.opensRange = W := by
    apply Opens.ext
    change ((iso.inv ≫ pullback.fst ιk ιℓ ≫ ιk).opensRange : Set T_K) = (W : Set T_K)
    rw [Scheme.Hom.opensRange_comp_of_isIso, Scheme.Hom.coe_opensRange,
      Scheme.Pullback.range_fst_comp, ← Scheme.Hom.coe_opensRange ιk,
      ← Scheme.Hom.coe_opensRange ιℓ, hrk, hrℓ]
    rfl
  have hle_kl : ⊤ ≤ ιkl ⁻¹ᵁ W := by
    rw [← hιkl_range]; exact (ιkl.preimage_opensRange).ge
  have hle_k : ⊤ ≤ ιk ⁻¹ᵁ tkOpen4 k := by rw [← hrk]; exact ιk.preimage_opensRange.ge
  have hle_ℓ : ⊤ ≤ ιℓ ⁻¹ᵁ tkOpen4 ℓ := by rw [← hrℓ]; exact ιℓ.preimage_opensRange.ge
  let ψ : Sec sTK W →+* Akl :=
    (ιkl.appLE W ⊤ hle_kl ≫ (Scheme.ΓSpecIso (CommRingCat.of Akl)).hom).hom
  have hψ_inj : Function.Injective ψ :=
    ((Scheme.ΓSpecIso (CommRingCat.of Akl)).commRingCatIsoToRingEquiv.bijective.comp
      (KunnethPullbackAux.bijective_appLE_of_eq ιkl (by rw [Scheme.Hom.image_top_eq_opensRange, hιkl_range]) hle_kl)).1
  let fk : CommRingCat.of (TKChartRing k) ⟶ CommRingCat.of Akl :=
    CommRingCat.ofHom (HomogeneousLocalization.awayMap TKGrad (ofBase_X_mem_TKGrad ℓ) rfl)
  let fℓ : CommRingCat.of (TKChartRing ℓ) ⟶ CommRingCat.of Akl :=
    CommRingCat.ofHom (HomogeneousLocalization.awayMap TKGrad (ofBase_X_mem_TKGrad k) (mul_comm xk xℓ))
  have hmap_k : ιkl = Spec.map fk ≫ ιk := by
    dsimp only [ιkl, fk]; rw [← Category.assoc, Proj.pullbackAwayιIso_inv_fst]
  have hmap_ℓ : ιkl = Spec.map fℓ ≫ ιℓ := by
    dsimp only [fℓ]; rw [hιkl_eq, ← Category.assoc, Proj.pullbackAwayιIso_inv_snd]
  have hψk : ∀ a : TKChartRing k, ψ (resk (tkChartSecEquiv k a)) = fk.hom a := fun a =>
    specMap_comp_appLE_apply fk ιk ιkl hmap_k hk hle_k hle_kl (tkChartSecEquiv k a) a
      (tkChartSecEquiv_symm_apply k a hle_k)
  have hψℓ : ∀ b : TKChartRing ℓ, ψ (resℓ (tkChartSecEquiv ℓ b)) = fℓ.hom b := fun b =>
    specMap_comp_appLE_apply fℓ ιℓ ιkl hmap_ℓ hℓ hle_ℓ hle_kl (tkChartSecEquiv ℓ b) b
      (tkChartSecEquiv_symm_apply ℓ b hle_ℓ)
  have hval_k : ∀ (d : ℕ) (a : CyclicGradRing K FptSymbols.genericH) (ha : a ∈ TKGrad (d • 1)),
      (fk.hom (HomogeneousLocalization.Away.mk TKGrad (ofBase_X_mem_TKGrad k) d a ha)).val =
      (Localization.mk (a * xℓ ^ d)
        (⟨(xk * xℓ) ^ d, Submonoid.pow_mem _ (Submonoid.mem_powers _) d⟩ : Submonoid.powers (xk * xℓ)) :
        Localization.Away (xk * xℓ)) := by
    intro d a ha
    exact HomogeneousLocalization.val_awayMap_mk TKGrad (ofBase_X_mem_TKGrad ℓ) rfl (d • 1) ⟨a, ha⟩ d
      (SetLike.pow_mem_graded d (ofBase_X_mem_TKGrad k))
  have hval_ℓ : ∀ (d : ℕ) (a : CyclicGradRing K FptSymbols.genericH) (ha : a ∈ TKGrad (d • 1)),
      (fℓ.hom (HomogeneousLocalization.Away.mk TKGrad (ofBase_X_mem_TKGrad ℓ) d a ha)).val =
      (Localization.mk (a * xk ^ d)
        (⟨(xk * xℓ) ^ d, Submonoid.pow_mem _ (Submonoid.mem_powers _) d⟩ : Submonoid.powers (xk * xℓ)) :
        Localization.Away (xk * xℓ)) := by
    intro d a ha
    exact HomogeneousLocalization.val_awayMap_mk TKGrad (ofBase_X_mem_TKGrad k) (mul_comm xk xℓ) (d • 1) ⟨a, ha⟩ d
      (SetLike.pow_mem_graded d (ofBase_X_mem_TKGrad ℓ))
  refine ⟨?_, ?_, ?_⟩
  · apply hψ_inj
    rw [map_mul, map_one, hψℓ, hψk]
    apply HomogeneousLocalization.val_injective
    rw [HomogeneousLocalization.val_mul, tkCoordAlg, tkCoordAlg, hval_ℓ, hval_k,
      Localization.mk_mul, HomogeneousLocalization.val_one, ← Localization.mk_one,
      Localization.mk_eq_mk_iff, Localization.r_iff_exists]
    refine ⟨1, ?_⟩
    simp only [OneMemClass.coe_one, one_mul, mul_one, pow_one, Submonoid.coe_mul]
    ring
  · intro j
    apply hψ_inj
    rw [map_mul, hψℓ, hψℓ, hψk]
    apply HomogeneousLocalization.val_injective
    rw [HomogeneousLocalization.val_mul, tkCoordAlg, tkCoordAlg, tkCoordAlg, hval_ℓ, hval_ℓ, hval_k,
      Localization.mk_mul, Localization.mk_eq_mk_iff, Localization.r_iff_exists]
    refine ⟨1, ?_⟩
    simp only [OneMemClass.coe_one, one_mul, pow_one, Submonoid.coe_mul]
    ring
  · apply hψ_inj
    rw [map_mul, map_pow, hψℓ, hψℓ, hψk]
    apply HomogeneousLocalization.val_injective
    rw [HomogeneousLocalization.val_mul, HomogeneousLocalization.val_pow,
      tkUAlg, tkCoordAlg, tkUAlg, hval_ℓ 2 uTK uTK_mem_TKGrad, hval_ℓ, hval_k 2 uTK uTK_mem_TKGrad,
      Localization.mk_pow, Localization.mk_mul, Localization.mk_eq_mk_iff, Localization.r_iff_exists]
    refine ⟨1, ?_⟩
    simp only [OneMemClass.coe_one, one_mul, pow_one, Submonoid.coe_mul, SubmonoidClass.coe_pow]
    dsimp only [xk]
    ring

end FptGysinClass

end

open CategoryTheory AlgebraicGeometry Opposite TopologicalSpace Limits
open HodgeComputer.CechDeRham FptNormContactSeed FptNormContactMap FptCech FptGysinClass

theorem solution (k ℓ : Fin 4) :
    let W := tkOpen4 k ⊓ tkOpen4 ℓ
    let hk : W ≤ tkOpen4 k := inf_le_left
    let hℓ : W ≤ tkOpen4 ℓ := inf_le_right
    let resk := secRes sTK hk
    let resℓ := secRes sTK hℓ
    let L := resℓ (tkChartSecEquiv ℓ (tkCoordAlg ℓ k))
    let Linv := resk (tkChartSecEquiv k (tkCoordAlg k ℓ))
    L * Linv = 1 ∧
    (∀ j : Fin 4, resℓ (tkChartSecEquiv ℓ (tkCoordAlg ℓ j)) =
      L * resk (tkChartSecEquiv k (tkCoordAlg k j))) ∧
    resℓ (tkChartSecEquiv ℓ (tkUAlg ℓ)) =
      L ^ 2 * resk (tkChartSecEquiv k (tkUAlg k)) :=
  FptGysinClass.tkChart_overlap k ℓ
