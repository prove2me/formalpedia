-- Prove2me | solution 1 for HodgeComputer.FourPlusTwoResidual.Proof.gysinBindP3_part1
-- status  : ACCEPTED   (prove)
-- author  : @benediamond
-- created : 2026-12-02T18:46:35.650506+00:00
-- url     : https://prove2.me/submissions/858f5c73-bb28-4f00-9964-e52be30c69d2

import Definitions.hex_c5.hex_01.Def_HodgeComputerFPT_GysinBindP3_Geom

set_option autoImplicit false

noncomputable section

open CategoryTheory AlgebraicGeometry Limits TopologicalSpace
open HodgeComputer.CechDeRham FptCech FptNormContactSeed FptNormContactMap FptGysinClass FptGysinBindAlg FptGysinBindChart
open scoped TensorProduct

namespace FptGysinBindP3

private lemma secRes_secPullback_apply {X Y : Scheme.{0}}
    {sX : X ⟶ SpecK} {sY : Y ⟶ SpecK} {f : X ⟶ Y} (hf : f ≫ sY = sX)
    {U : Y.Opens} {V W : X.Opens} (hVU : V ≤ f ⁻¹ᵁ U) (hWV : W ≤ V) (a : Sec sY U) :
    secRes sX hWV (secPullback hf hVU a) = secPullback hf (hWV.trans hVU) a := by
  change (f.appLE U V hVU ≫ X.presheaf.map (homOfLE hWV).op).hom a = _
  rw [Scheme.Hom.appLE_map]; rfl

private lemma secPullback_secRes_apply {X Y : Scheme.{0}}
    {sX : X ⟶ SpecK} {sY : Y ⟶ SpecK} {f : X ⟶ Y} (hf : f ≫ sY = sX)
    {U U' : Y.Opens} {W : X.Opens} (hU : U' ≤ U) (hWU' : W ≤ f ⁻¹ᵁ U') (a : Sec sY U) :
    secPullback hf hWU' (secRes sY hU a) = secPullback hf (hWU'.trans (f.preimage_mono hU)) a := by
  change (Y.presheaf.map (homOfLE hU).op ≫ f.appLE U' W hWU').hom a = _
  rw [Scheme.Hom.map_appLE]; rfl

private lemma secPullback_comp_apply {X Y Z : Scheme.{0}}
    {sX : X ⟶ SpecK} {sY : Y ⟶ SpecK} {sZ : Z ⟶ SpecK}
    {f : X ⟶ Y} {g : Y ⟶ Z} (hf : f ≫ sY = sX) (hg : g ≫ sZ = sY)
    {U : Z.Opens} {V : Y.Opens} {W : X.Opens}
    (hVW : W ≤ f ⁻¹ᵁ V) (hWU : V ≤ g ⁻¹ᵁ U) (a : Sec sZ U) :
    secPullback hf hVW (secPullback hg hWU a) =
      secPullback (f := f ≫ g) (by rw [Category.assoc, hg, hf])
        (hVW.trans (f.preimage_mono hWU)) a :=
  KunnethPullbackAux.appLE_appLE_apply f g U V W hWU hVW a

private lemma specMap_appLE_top {R S : CommRingCat.{0}} (f : R ⟶ S) :
    (Spec.map f).appLE ⊤ ⊤ le_top = (Spec.map f).appTop :=
  Scheme.Hom.appLE_eq_app (Spec.map f)

private lemma spec_appLE_comp_eq {X : Scheme.{0}} {R S : CommRingCat.{0}}
    {U V : X.Opens} (hVU : V ≤ U)
    (ι : Spec R ⟶ X) (ι' : Spec S ⟶ X) (f : R ⟶ S) (hmap : ι' = Spec.map f ≫ ι)
    (hle : ⊤ ≤ ι ⁻¹ᵁ U) (hle' : ⊤ ≤ ι' ⁻¹ᵁ V) (s : Γ(X, U)) :
    (Scheme.ΓSpecIso S).hom.hom ((ι'.appLE V ⊤ hle').hom ((X.presheaf.map (homOfLE hVU).op).hom s)) =
      f.hom ((Scheme.ΓSpecIso R).hom.hom ((ι.appLE U ⊤ hle).hom s)) := by
  have hres_eq : (X.presheaf.map (homOfLE hVU).op ≫ ι'.appLE V ⊤ hle').hom s =
      (ι'.appLE U ⊤ (hle'.trans (ι'.preimage_mono hVU))).hom s := by
    rw [Scheme.Hom.map_appLE]
  have heq2 := KunnethPullbackAux.appLE_eq_of_eq hmap U ⊤ (hle'.trans (ι'.preimage_mono hVU))
  have hsplit := (KunnethPullbackAux.appLE_appLE_apply (Spec.map f) ι U ⊤ ⊤ hle
    le_top s).symm
  change (Scheme.ΓSpecIso S).hom.hom ((X.presheaf.map (homOfLE hVU).op ≫ ι'.appLE V ⊤ hle').hom s) = _
  rw [hres_eq, congrArg (fun m => m.hom s) heq2, hsplit]
  have hcomp : (Spec.map f).appLE ⊤ ⊤ le_top ≫ (Scheme.ΓSpecIso S).hom =
      (Scheme.ΓSpecIso R).hom ≫ f := by
    rw [specMap_appLE_top]
    exact Scheme.ΓSpecIso_naturality f
  exact congrArg (fun m => m.hom ((ι.appLE U ⊤ hle).hom s)) hcomp

/-- Chart transition compatibility on `p3Open k ⊓ p3Open ℓ` in `ℙ³_K`:
`L = x_k / x_ℓ` satisfies `L * (x_ℓ / x_k) = 1` and `x_j / x_ℓ = L * (x_j / x_k)`. -/
lemma p3Chart_overlap (k ℓ : Fin 4) :
    let W := p3Open k ⊓ p3Open ℓ
    let hk : W ≤ p3Open k := inf_le_left
    let hℓ : W ≤ p3Open ℓ := inf_le_right
    let resk := secRes sP3 hk
    let resℓ := secRes sP3 hℓ
    let L := resℓ (p3ChartSecEquiv ℓ (p3CoordAlg ℓ k))
    let Linv := resk (p3ChartSecEquiv k (p3CoordAlg k ℓ))
    L * Linv = 1 ∧
    (∀ j : Fin 4, resℓ (p3ChartSecEquiv ℓ (p3CoordAlg ℓ j)) =
      L * resk (p3ChartSecEquiv k (p3CoordAlg k j))) := by
  intro W hk hℓ resk resℓ L Linv
  let xk : MvPolynomial (Fin 4) K := MvPolynomial.X k
  let xℓ : MvPolynomial (Fin 4) K := MvPolynomial.X ℓ
  let ιk := Proj.awayι P3Grad xk (x_mem_P3Grad' k) Nat.zero_lt_one
  let ιℓ := Proj.awayι P3Grad xℓ (x_mem_P3Grad' ℓ) Nat.zero_lt_one
  let iso := Proj.pullbackAwayιIso P3Grad (x_mem_P3Grad' k) Nat.zero_lt_one
    (x_mem_P3Grad' ℓ) Nat.zero_lt_one rfl
  let Akl := HomogeneousLocalization.Away P3Grad (xk * xℓ)
  let ιkl : Spec (CommRingCat.of Akl) ⟶ P3_K := iso.inv ≫ pullback.fst ιk ιℓ ≫ ιk
  have hrk : ιk.opensRange = p3Open k := Proj.opensRange_awayι P3Grad _ (x_mem_P3Grad' k) Nat.zero_lt_one
  have hrℓ : ιℓ.opensRange = p3Open ℓ := Proj.opensRange_awayι P3Grad _ (x_mem_P3Grad' ℓ) Nat.zero_lt_one
  have hιkl_eq : ιkl = iso.inv ≫ pullback.snd ιk ιℓ ≫ ιℓ := by
    dsimp only [ιkl]; rw [pullback.condition]
  have hιkl_range : ιkl.opensRange = W := by
    apply Opens.ext
    change ((iso.inv ≫ pullback.fst ιk ιℓ ≫ ιk).opensRange : Set P3_K) = (W : Set P3_K)
    rw [Scheme.Hom.opensRange_comp_of_isIso, Scheme.Hom.coe_opensRange,
      Scheme.Pullback.range_fst_comp, ← Scheme.Hom.coe_opensRange ιk,
      ← Scheme.Hom.coe_opensRange ιℓ, hrk, hrℓ]
    rfl
  have hle_kl : ⊤ ≤ ιkl ⁻¹ᵁ W := by rw [← hιkl_range]; exact ιkl.preimage_opensRange.ge
  have hle_k : ⊤ ≤ ιk ⁻¹ᵁ p3Open k := by rw [← hrk]; exact ιk.preimage_opensRange.ge
  have hle_ℓ : ⊤ ≤ ιℓ ⁻¹ᵁ p3Open ℓ := by rw [← hrℓ]; exact ιℓ.preimage_opensRange.ge
  let ψ : Sec sP3 W →+* Akl :=
    (ιkl.appLE W ⊤ hle_kl ≫ (Scheme.ΓSpecIso (CommRingCat.of Akl)).hom).hom
  have hψ_inj : Function.Injective ψ :=
    ((Scheme.ΓSpecIso (CommRingCat.of Akl)).commRingCatIsoToRingEquiv.bijective.comp
      (KunnethPullbackAux.bijective_appLE_of_eq ιkl (by rw [Scheme.Hom.image_top_eq_opensRange, hιkl_range]) hle_kl)).1
  let fk : CommRingCat.of (P3ChartRing k) ⟶ CommRingCat.of Akl :=
    CommRingCat.ofHom (HomogeneousLocalization.awayMap P3Grad (x_mem_P3Grad' ℓ) rfl)
  let fℓ : CommRingCat.of (P3ChartRing ℓ) ⟶ CommRingCat.of Akl :=
    CommRingCat.ofHom (HomogeneousLocalization.awayMap P3Grad (x_mem_P3Grad' k) (mul_comm xk xℓ))
  have hmap_k : ιkl = Spec.map fk ≫ ιk := by
    dsimp only [ιkl, fk]; rw [← Category.assoc, Proj.pullbackAwayιIso_inv_fst]
  have hmap_ℓ : ιkl = Spec.map fℓ ≫ ιℓ := by
    dsimp only [fℓ]; rw [hιkl_eq, ← Category.assoc, Proj.pullbackAwayιIso_inv_snd]
  have hψk : ∀ a : P3ChartRing k, ψ (resk (p3ChartSecEquiv k a)) = fk.hom a := fun a => by
    have h1 := spec_appLE_comp_eq hk ιk ιkl fk hmap_k hle_k hle_kl (p3ChartSecEquiv k a)
    have h2 : (Scheme.ΓSpecIso (CommRingCat.of (P3ChartRing k))).hom.hom
        ((ιk.appLE (p3Open k) ⊤ hle_k).hom (p3ChartSecEquiv k a)) = a :=
      (p3ChartSecEquiv k).symm_apply_apply a
    exact h1.trans (congrArg fk.hom h2)
  have hψℓ : ∀ a : P3ChartRing ℓ, ψ (resℓ (p3ChartSecEquiv ℓ a)) = fℓ.hom a := fun a => by
    have h1 := spec_appLE_comp_eq hℓ ιℓ ιkl fℓ hmap_ℓ hle_ℓ hle_kl (p3ChartSecEquiv ℓ a)
    have h2 : (Scheme.ΓSpecIso (CommRingCat.of (P3ChartRing ℓ))).hom.hom
        ((ιℓ.appLE (p3Open ℓ) ⊤ hle_ℓ).hom (p3ChartSecEquiv ℓ a)) = a :=
      (p3ChartSecEquiv ℓ).symm_apply_apply a
    exact h1.trans (congrArg fℓ.hom h2)
  have hval_k : ∀ (d : ℕ) (a : MvPolynomial (Fin 4) K) (ha : a ∈ P3Grad (d • 1)),
      (fk.hom (HomogeneousLocalization.Away.mk P3Grad (x_mem_P3Grad' k) d a ha)).val =
      (Localization.mk (a * xℓ ^ d)
        (⟨(xk * xℓ) ^ d, Submonoid.pow_mem _ (Submonoid.mem_powers _) d⟩ : Submonoid.powers (xk * xℓ)) :
        Localization.Away (xk * xℓ)) := fun d a ha =>
    HomogeneousLocalization.val_awayMap_mk P3Grad (x_mem_P3Grad' ℓ) rfl (d • 1) ⟨a, ha⟩ d
      (SetLike.pow_mem_graded d (x_mem_P3Grad' k))
  have hval_ℓ : ∀ (d : ℕ) (a : MvPolynomial (Fin 4) K) (ha : a ∈ P3Grad (d • 1)),
      (fℓ.hom (HomogeneousLocalization.Away.mk P3Grad (x_mem_P3Grad' ℓ) d a ha)).val =
      (Localization.mk (a * xk ^ d)
        (⟨(xk * xℓ) ^ d, Submonoid.pow_mem _ (Submonoid.mem_powers _) d⟩ : Submonoid.powers (xk * xℓ)) :
        Localization.Away (xk * xℓ)) := fun d a ha =>
    HomogeneousLocalization.val_awayMap_mk P3Grad (x_mem_P3Grad' k) (mul_comm xk xℓ) (d • 1) ⟨a, ha⟩ d
      (SetLike.pow_mem_graded d (x_mem_P3Grad' ℓ))
  refine ⟨?_, fun j => ?_⟩
  · apply hψ_inj
    rw [map_mul, map_one, hψℓ, hψk]
    apply HomogeneousLocalization.val_injective
    rw [HomogeneousLocalization.val_mul, p3CoordAlg, p3CoordAlg, hval_ℓ, hval_k,
      Localization.mk_mul, HomogeneousLocalization.val_one, ← Localization.mk_one,
      Localization.mk_eq_mk_iff, Localization.r_iff_exists]
    refine ⟨1, ?_⟩
    simp only [OneMemClass.coe_one, one_mul, mul_one, pow_one, Submonoid.coe_mul]
    ring
  · apply hψ_inj
    rw [map_mul, hψℓ, hψℓ, hψk]
    apply HomogeneousLocalization.val_injective
    rw [HomogeneousLocalization.val_mul, p3CoordAlg, p3CoordAlg, p3CoordAlg, hval_ℓ, hval_ℓ, hval_k,
      Localization.mk_mul, Localization.mk_eq_mk_iff, Localization.r_iff_exists]
    refine ⟨1, ?_⟩
    simp only [OneMemClass.coe_one, one_mul, pow_one, Submonoid.coe_mul]
    ring

lemma fromR1P3_eq_on_overlap (k ℓ : Fin 4) {W : U1_x_P3.Opens}
    (hk : W ≤ rectP3 k) (hℓ : W ≤ rectP3 ℓ) (a : R1) :
    secRes sU1xP3 hℓ (fromR1P3 ℓ a) = secRes sU1xP3 hk (fromR1P3 k a) := by
  change secRes sU1xP3 hℓ (secPullback prodDataU1xP3.h₁
      (prodRect_le_fst prodDataU1xP3.π₁ prodDataU1xP3.π₂ ⊤ (p3Open ℓ)) (r1SecEquiv a)) =
    secRes sU1xP3 hk (secPullback prodDataU1xP3.h₁
      (prodRect_le_fst prodDataU1xP3.π₁ prodDataU1xP3.π₂ ⊤ (p3Open k)) (r1SecEquiv a))
  rw [secRes_secPullback_apply, secRes_secPullback_apply]

lemma coordP3_self (k : Fin 4) : coordP3 k k = 1 := by
  rw [coordP3, p3CoordAlg_self, map_one]

lemma dehomP3_X (k j : Fin 4) : dehomP3 k (MvPolynomial.X j) = coordP3 k j :=
  MvPolynomial.eval₂Hom_X' _ _ j

lemma dehomP3_X_self (k : Fin 4) : dehomP3 k (MvPolynomial.X k) = 1 := by
  rw [dehomP3_X, coordP3_self]

lemma dehomP3_C (k : Fin 4) (a : R1) : dehomP3 k (MvPolynomial.C a) = fromR1P3 k a :=
  MvPolynomial.eval₂Hom_C _ _ a

/-- Overlap transition for `coordP3` on any `W ≤ rectP3 k ⊓ rectP3 ℓ`. -/
lemma coordP3_overlap (k ℓ : Fin 4) {W : U1_x_P3.Opens}
    (hk : W ≤ rectP3 k) (hℓ : W ≤ rectP3 ℓ) :
    let L := secRes sU1xP3 hℓ (coordP3 ℓ k)
    let Linv := secRes sU1xP3 hk (coordP3 k ℓ)
    L * Linv = 1 ∧
    (∀ j : Fin 4, secRes sU1xP3 hℓ (coordP3 ℓ j) = L * secRes sU1xP3 hk (coordP3 k j)) := by
  intro L Linv
  have hW_p3 : W ≤ prodDataU1xP3.π₂ ⁻¹ᵁ (p3Open k ⊓ p3Open ℓ) := by
    intro x hx
    have h1 : x ∈ prodDataU1xP3.π₂ ⁻¹ᵁ p3Open k := by rw [← rectP3_eq_preimage]; exact hk hx
    have h2 : x ∈ prodDataU1xP3.π₂ ⁻¹ᵁ p3Open ℓ := by rw [← rectP3_eq_preimage]; exact hℓ hx
    exact ⟨h1, h2⟩
  obtain ⟨hmul, hcoord⟩ := p3Chart_overlap k ℓ
  have hpull_k : ∀ a : P3ChartRing k,
      secRes sU1xP3 hk (fromP3 k a) =
        secPullback prodDataU1xP3.h₂ hW_p3 (secRes sP3 inf_le_left (p3ChartSecEquiv k a)) := fun a => by
    change secRes sU1xP3 hk (secPullback prodDataU1xP3.h₂
        (prodRect_le_snd prodDataU1xP3.π₁ prodDataU1xP3.π₂ ⊤ (p3Open k)) (p3ChartSecEquiv k a)) =
      secPullback prodDataU1xP3.h₂ hW_p3 (secRes sP3 inf_le_left (p3ChartSecEquiv k a))
    rw [secRes_secPullback_apply, secPullback_secRes_apply]
  have hpull_ℓ : ∀ a : P3ChartRing ℓ,
      secRes sU1xP3 hℓ (fromP3 ℓ a) =
        secPullback prodDataU1xP3.h₂ hW_p3 (secRes sP3 inf_le_right (p3ChartSecEquiv ℓ a)) := fun a => by
    change secRes sU1xP3 hℓ (secPullback prodDataU1xP3.h₂
        (prodRect_le_snd prodDataU1xP3.π₁ prodDataU1xP3.π₂ ⊤ (p3Open ℓ)) (p3ChartSecEquiv ℓ a)) =
      secPullback prodDataU1xP3.h₂ hW_p3 (secRes sP3 inf_le_right (p3ChartSecEquiv ℓ a))
    rw [secRes_secPullback_apply, secPullback_secRes_apply]
  refine ⟨?_, fun j => ?_⟩
  · dsimp only [L, Linv, coordP3]
    rw [hpull_ℓ, hpull_k, ← map_mul, hmul, map_one]
  · dsimp only [L, coordP3]
    rw [hpull_ℓ, hpull_ℓ, hpull_k, ← map_mul, hcoord j]

/-- Homogeneous polynomial chart transition on `U₁ ×_K ℙ³_K`:
`dehomP3 ℓ P = L ^ d * dehomP3 k P` where `L = secRes hℓ (coordP3 ℓ k)`. -/
lemma dehomP3_homog_trans (k ℓ : Fin 4) {W : U1_x_P3.Opens}
    (hk : W ≤ rectP3 k) (hℓ : W ≤ rectP3 ℓ)
    {d : ℕ} {P : MvPolynomial (Fin 4) R1} (hP : P.IsHomogeneous d) :
    secRes sU1xP3 hℓ (dehomP3 ℓ P) =
      (secRes sU1xP3 hℓ (coordP3 ℓ k)) ^ d * secRes sU1xP3 hk (dehomP3 k P) := by
  let L := secRes sU1xP3 hℓ (coordP3 ℓ k)
  obtain ⟨_, hcoord⟩ := coordP3_overlap k ℓ hk hℓ
  rw [P.as_sum, map_sum, map_sum, map_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hdeg : ∑ i : Fin 4, m i = d := by
    have h1 := hP (MvPolynomial.mem_support_iff.mp hm)
    simpa [Finsupp.weight_apply, Finsupp.sum_fintype] using h1
  simp only [dehomP3, MvPolynomial.eval₂Hom_monomial, map_mul, Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
    map_prod, map_pow]
  have hcoeff : secRes sU1xP3 hℓ ((fromR1P3 ℓ).toRingHom (P.coeff m)) =
      secRes sU1xP3 hk ((fromR1P3 k).toRingHom (P.coeff m)) :=
    fromR1P3_eq_on_overlap k ℓ hk hℓ (P.coeff m)
  have hprod : (∏ i : Fin 4, secRes sU1xP3 hℓ (coordP3 ℓ i) ^ m i) =
      L ^ d * ∏ i : Fin 4, secRes sU1xP3 hk (coordP3 k i) ^ m i := by
    have hstep : (∏ i : Fin 4, secRes sU1xP3 hℓ (coordP3 ℓ i) ^ m i) =
        ∏ i : Fin 4, L ^ m i * secRes sU1xP3 hk (coordP3 k i) ^ m i :=
      Finset.prod_congr rfl fun i _ => by rw [hcoord i, mul_pow]
    rw [hstep, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, hdeg]
  rw [hcoeff, hprod]; ring

lemma piTK_preimage_p3Open (k : Fin 4) : piTK ⁻¹ᵁ p3Open k = tkOpen4 k := by
  apply Opens.ext; ext x
  change piTK x ∈ p3Open k ↔ x ∈ tkOpen4 k
  have hcov : x ∈ ⨆ j : Fin 4, tkOpen4 j := by rw [iSup_tkOpen4_eq_top]; trivial
  obtain ⟨j, hj⟩ := Opens.mem_iSup.mp hcov
  let ιj := Proj.awayι TKGrad (CyclicGradRing.ofBase (H := FptSymbols.genericH) (MvPolynomial.X j))
    (ofBase_X_mem_TKGrad j) Nat.zero_lt_one
  have hrj : ιj.opensRange = tkOpen4 j :=
    Proj.opensRange_awayι TKGrad _ (ofBase_X_mem_TKGrad j) Nat.zero_lt_one
  obtain ⟨y, rfl⟩ : ∃ y, ιj y = x := by
    have : x ∈ Set.range ιj := by rwa [← Scheme.Hom.coe_opensRange, hrj]
    exact this
  have hpi : piTK (ιj y) =
      Proj.awayι P3Grad (MvPolynomial.X j) (x_mem_P3Grad' j) Nat.zero_lt_one
        (Spec.map (CommRingCat.ofHom (ofBaseAwayP3 j)) y) := by
    change (ιj ≫ piTK) y = _
    rw [awayι_comp_piTK_P3 j]; rfl
  rw [hpi]
  have hL : Proj.awayι P3Grad (MvPolynomial.X j) (x_mem_P3Grad' j) Nat.zero_lt_one
        (Spec.map (CommRingCat.ofHom (ofBaseAwayP3 j)) y) ∈ p3Open k ↔
      Spec.map (CommRingCat.ofHom (ofBaseAwayP3 j)) y ∈
        Proj.awayι P3Grad (MvPolynomial.X j) (x_mem_P3Grad' j) Nat.zero_lt_one ⁻¹ᵁ p3Open k := Iff.rfl
  have hR : ιj y ∈ tkOpen4 k ↔ y ∈ ιj ⁻¹ᵁ tkOpen4 k := Iff.rfl
  rw [hL, hR]
  dsimp only [p3Open, tkOpen4, ιj]
  rw [Proj.awayι_preimage_basicOpen P3Grad (x_mem_P3Grad' j) Nat.zero_lt_one (x_mem_P3Grad' k) Nat.zero_lt_one,
    Proj.awayι_preimage_basicOpen TKGrad (ofBase_X_mem_TKGrad j) Nat.zero_lt_one (ofBase_X_mem_TKGrad k) Nat.zero_lt_one]
  have helemP : HomogeneousLocalization.Away.isLocalizationElem (x_mem_P3Grad' j) (x_mem_P3Grad' k) =
      p3CoordAlg j k := by
    apply HomogeneousLocalization.val_injective
    simp only [HomogeneousLocalization.Away.isLocalizationElem, p3CoordAlg,
      HomogeneousLocalization.Away.mk, HomogeneousLocalization.val_mk, pow_one]
  have helemT : HomogeneousLocalization.Away.isLocalizationElem
      (ofBase_X_mem_TKGrad j) (ofBase_X_mem_TKGrad k) = tkCoordAlg j k := by
    apply HomogeneousLocalization.val_injective
    simp only [HomogeneousLocalization.Away.isLocalizationElem, tkCoordAlg,
      HomogeneousLocalization.Away.mk, HomogeneousLocalization.val_mk, pow_one]
  rw [helemP, helemT]
  have heq : ofBaseAwayP3 j (p3CoordAlg j k) = tkCoordAlg j k := by
    apply HomogeneousLocalization.val_injective
    simp only [ofBaseAwayP3, p3CoordAlg, tkCoordAlg, HomogeneousLocalization.Away.mk,
      HomogeneousLocalization.map_mk, HomogeneousLocalization.val_mk]
    congr 1
    exact Subtype.ext (by simp only [pow_one]; rfl)
  change p3CoordAlg j k ∉ (PrimeSpectrum.comap (ofBaseAwayP3 j) y).asIdeal ↔
    tkCoordAlg j k ∉ y.asIdeal
  change ofBaseAwayP3 j (p3CoordAlg j k) ∉ y.asIdeal ↔ tkCoordAlg j k ∉ y.asIdeal
  rw [heq]

lemma idPiU1_preimage_rectP3 (k : Fin 4) : idPiU1 ⁻¹ᵁ rectP3 k = rectOpen k := by
  rw [rectP3_eq_preimage, rectOpen_eq_preimage, ← Scheme.Hom.comp_preimage, idPiU1_comp_π₂,
    Scheme.Hom.comp_preimage, piTK_preimage_p3Open]

lemma secPullback_piTK_p3Chart (k : Fin 4) (a : P3ChartRing k) :
    secPullback piTK_comp_sP3 (le_of_eq (piTK_preimage_p3Open k).symm) (p3ChartSecEquiv k a) =
      tkChartSecEquiv k (ofBaseAwayP3 k a) := by
  apply (tkChartSecEquiv k).symm.injective
  rw [AlgEquiv.symm_apply_apply]
  let ιkT := Proj.awayι TKGrad (CyclicGradRing.ofBase (H := FptSymbols.genericH) (MvPolynomial.X k))
    (ofBase_X_mem_TKGrad k) Nat.zero_lt_one
  let ιkP := Proj.awayι P3Grad (MvPolynomial.X k) (x_mem_P3Grad' k) Nat.zero_lt_one
  have hrT : ιkT.opensRange = tkOpen4 k := Proj.opensRange_awayι TKGrad _ (ofBase_X_mem_TKGrad k) Nat.zero_lt_one
  have hrP : ιkP.opensRange = p3Open k := Proj.opensRange_awayι P3Grad _ (x_mem_P3Grad' k) Nat.zero_lt_one
  have hleT : ⊤ ≤ ιkT ⁻¹ᵁ tkOpen4 k := by rw [← hrT]; exact ιkT.preimage_opensRange.ge
  have hleP : ⊤ ≤ ιkP ⁻¹ᵁ p3Open k := by rw [← hrP]; exact ιkP.preimage_opensRange.ge
  have hleComp : ⊤ ≤ (ιkT ≫ piTK) ⁻¹ᵁ p3Open k :=
    hleT.trans (ιkT.preimage_mono (le_of_eq (piTK_preimage_p3Open k).symm))
  change (Scheme.ΓSpecIso (CommRingCat.of (TKChartRing k))).hom.hom
    ((ιkT.appLE (tkOpen4 k) ⊤ hleT).hom
      ((piTK.appLE (p3Open k) (tkOpen4 k) (le_of_eq (piTK_preimage_p3Open k).symm)).hom
        (p3ChartSecEquiv k a))) = ofBaseAwayP3 k a
  rw [KunnethPullbackAux.appLE_appLE_apply ιkT piTK (p3Open k) (tkOpen4 k) ⊤
    (le_of_eq (piTK_preimage_p3Open k).symm) hleT (p3ChartSecEquiv k a)]
  have heq := KunnethPullbackAux.appLE_eq_of_eq (awayι_comp_piTK_P3 k) (p3Open k) ⊤ hleComp
  rw [congrArg (fun m => m.hom (p3ChartSecEquiv k a)) heq]
  have hsplit := (KunnethPullbackAux.appLE_appLE_apply
    (Spec.map (CommRingCat.ofHom (ofBaseAwayP3 k))) ιkP (p3Open k) ⊤ ⊤ hleP
    le_top (p3ChartSecEquiv k a)).symm
  rw [hsplit]
  have hcomp : (Spec.map (CommRingCat.ofHom (ofBaseAwayP3 k))).appLE ⊤ ⊤ le_top ≫
      (Scheme.ΓSpecIso (CommRingCat.of (TKChartRing k))).hom =
      (Scheme.ΓSpecIso (CommRingCat.of (P3ChartRing k))).hom ≫
        CommRingCat.ofHom (ofBaseAwayP3 k) := by
    rw [specMap_appLE_top]
    exact Scheme.ΓSpecIso_naturality (CommRingCat.ofHom (ofBaseAwayP3 k))
  have hstep := congrArg (fun m => m.hom ((ιkP.appLE (p3Open k) ⊤ hleP).hom (p3ChartSecEquiv k a))) hcomp
  have hinv : (Scheme.ΓSpecIso (CommRingCat.of (P3ChartRing k))).hom.hom
      ((ιkP.appLE (p3Open k) ⊤ hleP).hom (p3ChartSecEquiv k a)) = a :=
    (p3ChartSecEquiv k).symm_apply_apply a
  change ((Spec.map (CommRingCat.ofHom (ofBaseAwayP3 k))).appLE ⊤ ⊤ le_top ≫
      (Scheme.ΓSpecIso (CommRingCat.of (TKChartRing k))).hom).hom _ = _
  rw [hstep]
  exact congrArg (ofBaseAwayP3 k) hinv

lemma secPullback_idPiU1_fromR1P3 (k : Fin 4) (a : R1) :
    secPullback idPiU1_comp_sU1xP3 (le_of_eq (idPiU1_preimage_rectP3 k).symm) (fromR1P3 k a) =
      fromR1 k a := by
  change secPullback idPiU1_comp_sU1xP3 (le_of_eq (idPiU1_preimage_rectP3 k).symm)
      (secPullback prodDataU1xP3.h₁ (prodRect_le_fst prodDataU1xP3.π₁ prodDataU1xP3.π₂ ⊤ (p3Open k))
        (r1SecEquiv a)) =
    secPullback prodDataU1xTK.h₁ (prodRect_le_fst prodDataU1xTK.π₁ prodDataU1xTK.π₂ ⊤ (tkOpen4 k))
      (r1SecEquiv a)
  rw [secPullback_comp_apply]
  exact congrArg (fun m => m.hom (r1SecEquiv a))
    (KunnethPullbackAux.appLE_eq_of_eq idPiU1_comp_π₁ ⊤ (rectOpen k) (fun _ _ => trivial))

lemma secPullback_idPiU1_coordP3 (k j : Fin 4) :
    secPullback idPiU1_comp_sU1xP3 (le_of_eq (idPiU1_preimage_rectP3 k).symm) (coordP3 k j) =
      coordRect k j := by
  change secPullback idPiU1_comp_sU1xP3 (le_of_eq (idPiU1_preimage_rectP3 k).symm)
      (secPullback prodDataU1xP3.h₂ (prodRect_le_snd prodDataU1xP3.π₁ prodDataU1xP3.π₂ ⊤ (p3Open k))
        (p3ChartSecEquiv k (p3CoordAlg k j))) =
    secPullback prodDataU1xTK.h₂ (prodRect_le_snd prodDataU1xTK.π₁ prodDataU1xTK.π₂ ⊤ (tkOpen4 k))
      (tkChartSecEquiv k (tkCoordAlg k j))
  rw [secPullback_comp_apply]
  have hle : rectOpen k ≤ (idPiU1 ≫ prodDataU1xP3.π₂) ⁻¹ᵁ p3Open k :=
    (le_of_eq (idPiU1_preimage_rectP3 k).symm).trans
      (idPiU1.preimage_mono (prodRect_le_snd prodDataU1xP3.π₁ prodDataU1xP3.π₂ ⊤ (p3Open k)))
  have h1 := congrArg (fun m => m.hom (p3ChartSecEquiv k (p3CoordAlg k j)))
    (KunnethPullbackAux.appLE_eq_of_eq idPiU1_comp_π₂ (p3Open k) (rectOpen k) hle)
  have h2 := secPullback_comp_apply (f := prodDataU1xTK.π₂) (g := piTK)
    prodDataU1xTK.h₂ piTK_comp_sP3
    (prodRect_le_snd prodDataU1xTK.π₁ prodDataU1xTK.π₂ ⊤ (tkOpen4 k))
    (le_of_eq (piTK_preimage_p3Open k).symm) (p3ChartSecEquiv k (p3CoordAlg k j))
  change ((idPiU1 ≫ prodDataU1xP3.π₂).appLE (p3Open k) (rectOpen k) hle).hom
    (p3ChartSecEquiv k (p3CoordAlg k j)) = _
  rw [h1]
  have h3 : ((prodDataU1xTK.π₂ ≫ piTK).appLE (p3Open k) (rectOpen k) _).hom
        (p3ChartSecEquiv k (p3CoordAlg k j)) =
      secPullback prodDataU1xTK.h₂ (prodRect_le_snd prodDataU1xTK.π₁ prodDataU1xTK.π₂ ⊤ (tkOpen4 k))
        (secPullback piTK_comp_sP3 (le_of_eq (piTK_preimage_p3Open k).symm)
          (p3ChartSecEquiv k (p3CoordAlg k j))) := h2.symm
  rw [h3, secPullback_piTK_p3Chart]
  congr 2
  apply HomogeneousLocalization.val_injective
  simp only [ofBaseAwayP3, p3CoordAlg, tkCoordAlg, HomogeneousLocalization.Away.mk,
    HomogeneousLocalization.map_mk, HomogeneousLocalization.val_mk]
  congr 1
  exact Subtype.ext (by simp only [pow_one]; rfl)

lemma secPullback_idPiU1_dehomP3 (k : Fin 4) (P : MvPolynomial (Fin 4) R1) :
    secPullback idPiU1_comp_sU1xP3 (le_of_eq (idPiU1_preimage_rectP3 k).symm) (dehomP3 k P) =
      dehom k P := by
  have hhom : (secPullback idPiU1_comp_sU1xP3 (le_of_eq (idPiU1_preimage_rectP3 k).symm)).toRingHom.comp
      (dehomP3 k) = dehom k := by
    apply MvPolynomial.ringHom_ext
    · intro a; simp only [RingHom.comp_apply, dehomP3_C, dehom_C]; exact secPullback_idPiU1_fromR1P3 k a
    · intro j; simp only [RingHom.comp_apply, dehomP3_X, dehom_X]; exact secPullback_idPiU1_coordP3 k j
  exact RingHom.congr_fun hhom P

end FptGysinBindP3

end

theorem solution : FptGysinBindP3.GysinBindP3Part1Bundle where
  p3Chart_overlap := FptGysinBindP3.p3Chart_overlap
  fromR1P3_eq_on_overlap := FptGysinBindP3.fromR1P3_eq_on_overlap
  coordP3_self := FptGysinBindP3.coordP3_self
  dehomP3_X := FptGysinBindP3.dehomP3_X
  dehomP3_X_self := FptGysinBindP3.dehomP3_X_self
  dehomP3_C := FptGysinBindP3.dehomP3_C
  coordP3_overlap := FptGysinBindP3.coordP3_overlap
  dehomP3_homog_trans := FptGysinBindP3.dehomP3_homog_trans
  piTK_preimage_p3Open := FptGysinBindP3.piTK_preimage_p3Open
  idPiU1_preimage_rectP3 := FptGysinBindP3.idPiU1_preimage_rectP3
  secPullback_piTK_p3Chart := FptGysinBindP3.secPullback_piTK_p3Chart
  secPullback_idPiU1_fromR1P3 := FptGysinBindP3.secPullback_idPiU1_fromR1P3
  secPullback_idPiU1_coordP3 := FptGysinBindP3.secPullback_idPiU1_coordP3
  secPullback_idPiU1_dehomP3 := FptGysinBindP3.secPullback_idPiU1_dehomP3
