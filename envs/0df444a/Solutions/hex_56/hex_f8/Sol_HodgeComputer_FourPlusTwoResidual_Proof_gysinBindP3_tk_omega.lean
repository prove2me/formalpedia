-- Prove2me | solution 1 for HodgeComputer.FourPlusTwoResidual.Proof.gysinBindP3_tk_omega
-- status  : ACCEPTED   (prove)
-- author  : @benediamond
-- created : 2026-12-02T18:45:47.188397+00:00
-- url     : https://prove2.me/submissions/953ffb6a-efc1-4613-82dd-6f796c9b1258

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

private lemma omegaGraded_ofBase (p : MvPolynomial (Fin 4) K) :
    omegaGraded (CyclicGradRing.ofBase (H := FptSymbols.genericH) p) =
      CyclicGradRing.ofBase (H := FptSymbols.genericH) p := by
  apply CyclicGradRing.ext <;> simp [omegaGraded, CyclicGradRing.omegaAut, CyclicGradRing.ofBase]

lemma omegaTK_preimage_tkOpen4 (k : Fin 4) : omegaTK ⁻¹ᵁ tkOpen4 k = tkOpen4 k := by
  apply Opens.ext; ext x
  change omegaTK x ∈ tkOpen4 k ↔ x ∈ tkOpen4 k
  have hcov : x ∈ ⨆ j : Fin 4, tkOpen4 j := by rw [iSup_tkOpen4_eq_top]; trivial
  obtain ⟨j, hj⟩ := Opens.mem_iSup.mp hcov
  let ιj := Proj.awayι TKGrad (CyclicGradRing.ofBase (H := FptSymbols.genericH) (MvPolynomial.X j))
    (ofBase_X_mem_TKGrad j) Nat.zero_lt_one
  have hrj : ιj.opensRange = tkOpen4 j :=
    Proj.opensRange_awayι TKGrad _ (ofBase_X_mem_TKGrad j) Nat.zero_lt_one
  obtain ⟨y, rfl⟩ : ∃ y, ιj y = x := by
    have : x ∈ Set.range ιj := by rwa [← Scheme.Hom.coe_opensRange, hrj]
    exact this
  have hom : omegaTK (ιj y) = ιj (Spec.map (CommRingCat.ofHom (omegaAwayMap j)) y) := by
    change (ιj ≫ omegaTK) y = _
    rw [awayι_comp_omegaTK j]; rfl
  rw [hom]
  have hL : ιj (Spec.map (CommRingCat.ofHom (omegaAwayMap j)) y) ∈ tkOpen4 k ↔
      Spec.map (CommRingCat.ofHom (omegaAwayMap j)) y ∈ ιj ⁻¹ᵁ tkOpen4 k := Iff.rfl
  have hR : ιj y ∈ tkOpen4 k ↔ y ∈ ιj ⁻¹ᵁ tkOpen4 k := Iff.rfl
  rw [hL, hR]
  dsimp only [tkOpen4, ιj]
  rw [Proj.awayι_preimage_basicOpen TKGrad (ofBase_X_mem_TKGrad j) Nat.zero_lt_one
    (ofBase_X_mem_TKGrad k) Nat.zero_lt_one]
  have helemT : HomogeneousLocalization.Away.isLocalizationElem
      (ofBase_X_mem_TKGrad j) (ofBase_X_mem_TKGrad k) = tkCoordAlg j k := by
    apply HomogeneousLocalization.val_injective
    simp only [HomogeneousLocalization.Away.isLocalizationElem, tkCoordAlg,
      HomogeneousLocalization.Away.mk, HomogeneousLocalization.val_mk, pow_one]
  rw [helemT]
  have hfix : omegaAwayMap j (tkCoordAlg j k) = tkCoordAlg j k := by
    apply HomogeneousLocalization.val_injective
    simp only [omegaAwayMap, tkCoordAlg, HomogeneousLocalization.Away.mk,
      HomogeneousLocalization.map_mk, HomogeneousLocalization.val_mk]
    congr 1
    · exact omegaGraded_ofBase _
    · exact Subtype.ext (by
        change omegaGraded (CyclicGradRing.ofBase (H := FptSymbols.genericH) (MvPolynomial.X j) ^ 1) = _
        rw [map_pow, omegaGraded_ofBase])
  change tkCoordAlg j k ∉ (PrimeSpectrum.comap (omegaAwayMap j) y).asIdeal ↔
    tkCoordAlg j k ∉ y.asIdeal
  change omegaAwayMap j (tkCoordAlg j k) ∉ y.asIdeal ↔ tkCoordAlg j k ∉ y.asIdeal
  rw [hfix]

lemma secPullback_omegaTK_tkChart (k : Fin 4) (a : TKChartRing k) :
    secPullback omegaTK_comp_sTK_P3_geom (le_of_eq (omegaTK_preimage_tkOpen4 k).symm) (tkChartSecEquiv k a) =
      tkChartSecEquiv k (omegaAwayMap k a) := by
  apply (tkChartSecEquiv k).symm.injective
  rw [AlgEquiv.symm_apply_apply]
  let ιk := Proj.awayι TKGrad (CyclicGradRing.ofBase (H := FptSymbols.genericH) (MvPolynomial.X k))
    (ofBase_X_mem_TKGrad k) Nat.zero_lt_one
  have hrT : ιk.opensRange = tkOpen4 k := Proj.opensRange_awayι TKGrad _ (ofBase_X_mem_TKGrad k) Nat.zero_lt_one
  have hleT : ⊤ ≤ ιk ⁻¹ᵁ tkOpen4 k := by rw [← hrT]; exact ιk.preimage_opensRange.ge
  have hleComp : ⊤ ≤ (ιk ≫ omegaTK) ⁻¹ᵁ tkOpen4 k :=
    hleT.trans (ιk.preimage_mono (le_of_eq (omegaTK_preimage_tkOpen4 k).symm))
  let f := CommRingCat.ofHom (omegaAwayMap k)
  change (Scheme.ΓSpecIso (CommRingCat.of (TKChartRing k))).hom.hom
    ((ιk.appLE (tkOpen4 k) ⊤ hleT).hom
      ((omegaTK.appLE (tkOpen4 k) (tkOpen4 k) (le_of_eq (omegaTK_preimage_tkOpen4 k).symm)).hom
        (tkChartSecEquiv k a))) = f.hom a
  rw [KunnethPullbackAux.appLE_appLE_apply ιk omegaTK (tkOpen4 k) (tkOpen4 k) ⊤
    (le_of_eq (omegaTK_preimage_tkOpen4 k).symm) hleT (tkChartSecEquiv k a)]
  have heq := KunnethPullbackAux.appLE_eq_of_eq (awayι_comp_omegaTK k) (tkOpen4 k) ⊤ hleComp
  rw [congrArg (fun m => m.hom (tkChartSecEquiv k a)) heq]
  have hsplit := (KunnethPullbackAux.appLE_appLE_apply (Spec.map f) ιk (tkOpen4 k) ⊤ ⊤
    hleT le_top (tkChartSecEquiv k a)).symm
  rw [hsplit]
  have hcomp : (Spec.map f).appLE ⊤ ⊤ le_top ≫
      (Scheme.ΓSpecIso (CommRingCat.of (TKChartRing k))).hom =
      (Scheme.ΓSpecIso (CommRingCat.of (TKChartRing k))).hom ≫ f := by
    rw [specMap_appLE_top]
    exact Scheme.ΓSpecIso_naturality f
  have hstep := congrArg (fun m => m.hom ((ιk.appLE (tkOpen4 k) ⊤ hleT).hom (tkChartSecEquiv k a))) hcomp
  have hinv : (Scheme.ΓSpecIso (CommRingCat.of (TKChartRing k))).hom.hom
      ((ιk.appLE (tkOpen4 k) ⊤ hleT).hom (tkChartSecEquiv k a)) = a :=
    (tkChartSecEquiv k).symm_apply_apply a
  change ((Spec.map f).appLE ⊤ ⊤ le_top ≫
      (Scheme.ΓSpecIso (CommRingCat.of (TKChartRing k))).hom).hom _ = _
  rw [hstep]
  exact congrArg f.hom hinv

lemma idOmegaU1_comp_ι : idOmegaU1 ≫ U1_x_TK_open.ι = U1_x_TK_open.ι ≫ prodIdOmegaCxTK :=
  IsOpenImmersion.lift_fac _ _ _

lemma idOmegaU1_comp_π₁ : idOmegaU1 ≫ prodDataU1xTK.π₁ = prodDataU1xTK.π₁ := by
  have hres : prodDataU1xTK.π₁ ≫ curveU1.ι = U1_x_TK_open.ι ≫ prodDataCxTK.π₁ :=
    KProdData.restrictLeft_π₁_ι prodDataCxTK curveU1
  have h1 : (idOmegaU1 ≫ prodDataU1xTK.π₁) ≫ curveU1.ι = prodDataU1xTK.π₁ ≫ curveU1.ι := by
    rw [Category.assoc, hres, ← Category.assoc, idOmegaU1_comp_ι, Category.assoc]
    change U1_x_TK_open.ι ≫ prodIdOmegaCxTK ≫ pullback.fst sC sTK = U1_x_TK_open.ι ≫ pullback.fst sC sTK
    rw [prodIdOmegaCxTK, pullback.lift_fst]
  exact (cancel_mono curveU1.ι).mp h1

lemma idOmegaU1_comp_π₂ : idOmegaU1 ≫ prodDataU1xTK.π₂ = prodDataU1xTK.π₂ ≫ omegaTK := by
  change idOmegaU1 ≫ U1_x_TK_open.ι ≫ pullback.snd sC sTK = _
  rw [← Category.assoc, idOmegaU1_comp_ι, Category.assoc, prodIdOmegaCxTK, pullback.lift_snd]
  rfl

lemma idOmegaU1_comp_sU1xTK : idOmegaU1 ≫ sU1xTK = sU1xTK := by
  rw [← prodDataU1xTK.h₁, ← Category.assoc, idOmegaU1_comp_π₁]

lemma idOmegaU1_preimage_rectOpen (k : Fin 4) : idOmegaU1 ⁻¹ᵁ rectOpen k = rectOpen k := by
  rw [rectOpen_eq_preimage, ← Scheme.Hom.comp_preimage, idOmegaU1_comp_π₂,
    Scheme.Hom.comp_preimage, omegaTK_preimage_tkOpen4]

lemma secPullback_idOmegaU1_fromR1 (k : Fin 4) (a : R1) :
    secPullback idOmegaU1_comp_sU1xTK (le_of_eq (idOmegaU1_preimage_rectOpen k).symm) (fromR1 k a) =
      fromR1 k a := by
  have h1 := secPullback_comp_apply idOmegaU1_comp_sU1xTK prodDataU1xTK.h₁
    (le_of_eq (idOmegaU1_preimage_rectOpen k).symm)
    (prodRect_le_fst prodDataU1xTK.π₁ prodDataU1xTK.π₂ ⊤ (tkOpen4 k)) (r1SecEquiv a)
  exact h1.trans (congrArg (fun m => m.hom (r1SecEquiv a))
    (KunnethPullbackAux.appLE_eq_of_eq idOmegaU1_comp_π₁ ⊤ (rectOpen k) (fun _ _ => trivial)))

lemma secPullback_idOmegaU1_fromTK (k : Fin 4) (a : TKChartRing k) :
    secPullback idOmegaU1_comp_sU1xTK (le_of_eq (idOmegaU1_preimage_rectOpen k).symm) (fromTK k a) =
      fromTK k (omegaAwayMap k a) := by
  have hcomp := secPullback_comp_apply idOmegaU1_comp_sU1xTK prodDataU1xTK.h₂
    (le_of_eq (idOmegaU1_preimage_rectOpen k).symm)
    (prodRect_le_snd prodDataU1xTK.π₁ prodDataU1xTK.π₂ ⊤ (tkOpen4 k)) (tkChartSecEquiv k a)
  have hle : rectOpen k ≤ (idOmegaU1 ≫ prodDataU1xTK.π₂) ⁻¹ᵁ tkOpen4 k :=
    (le_of_eq (idOmegaU1_preimage_rectOpen k).symm).trans
      (idOmegaU1.preimage_mono (prodRect_le_snd prodDataU1xTK.π₁ prodDataU1xTK.π₂ ⊤ (tkOpen4 k)))
  have h1 := congrArg (fun m => m.hom (tkChartSecEquiv k a))
    (KunnethPullbackAux.appLE_eq_of_eq idOmegaU1_comp_π₂ (tkOpen4 k) (rectOpen k) hle)
  have h2 := secPullback_comp_apply (f := prodDataU1xTK.π₂) (g := omegaTK)
    prodDataU1xTK.h₂ omegaTK_comp_sTK_P3_geom
    (prodRect_le_snd prodDataU1xTK.π₁ prodDataU1xTK.π₂ ⊤ (tkOpen4 k))
    (le_of_eq (omegaTK_preimage_tkOpen4 k).symm) (tkChartSecEquiv k a)
  refine hcomp.trans ?_
  change ((idOmegaU1 ≫ prodDataU1xTK.π₂).appLE (tkOpen4 k) (rectOpen k) hle).hom
    (tkChartSecEquiv k a) = _
  rw [h1]
  have h3 : ((prodDataU1xTK.π₂ ≫ omegaTK).appLE (tkOpen4 k) (rectOpen k) _).hom (tkChartSecEquiv k a) =
      secPullback prodDataU1xTK.h₂ (prodRect_le_snd prodDataU1xTK.π₁ prodDataU1xTK.π₂ ⊤ (tkOpen4 k))
        (secPullback omegaTK_comp_sTK_P3_geom (le_of_eq (omegaTK_preimage_tkOpen4 k).symm)
          (tkChartSecEquiv k a)) := h2.symm
  exact h3.trans (by rw [secPullback_omegaTK_tkChart]; rfl)

lemma secPullback_idOmegaU1_coordRect (k j : Fin 4) :
    secPullback idOmegaU1_comp_sU1xTK (le_of_eq (idOmegaU1_preimage_rectOpen k).symm) (coordRect k j) =
      coordRect k j := by
  dsimp only [coordRect]
  rw [secPullback_idOmegaU1_fromTK]
  congr 1
  apply HomogeneousLocalization.val_injective
  simp only [tkCoordAlg, omegaAwayMap, HomogeneousLocalization.Away.mk,
    HomogeneousLocalization.map_mk, HomogeneousLocalization.val_mk]
  congr 1
  · exact omegaGraded_ofBase _
  · exact Subtype.ext (by
      change omegaGraded (CyclicGradRing.ofBase (H := FptSymbols.genericH) (MvPolynomial.X k) ^ 1) = _
      rw [map_pow, omegaGraded_ofBase])

lemma secPullback_idOmegaU1_uRect (k : Fin 4) :
    secPullback idOmegaU1_comp_sU1xTK (le_of_eq (idOmegaU1_preimage_rectOpen k).symm) (uRect k) =
      zeta3K • uRect k := by
  dsimp only [uRect]
  rw [secPullback_idOmegaU1_fromTK]
  have hmul : omegaAwayMap k (tkUAlg k) = algebraMap K (TKChartRing k) zeta3K * tkUAlg k := by
    apply HomogeneousLocalization.val_injective
    rw [HomogeneousLocalization.val_mul]
    have h0 : algebraMap K (TKChartRing k) zeta3K =
        HomogeneousLocalization.mk { deg := 0, num := tkZeroEquiv zeta3K, den := 1, den_mem := one_mem _ } := rfl
    rw [h0]
    simp only [tkUAlg, omegaAwayMap, HomogeneousLocalization.Away.mk,
      HomogeneousLocalization.map_mk, HomogeneousLocalization.val_mk, Localization.mk_mul]
    congr 1
    · apply CyclicGradRing.ext
      · simp [uTK, tkZeroEquiv, omegaGraded, CyclicGradRing.omegaAut, CyclicGradRing.uGen,
          CyclicGradRing.ofBase, CyclicGradRing.mul_p0]
      · simp [uTK, tkZeroEquiv, omegaGraded, CyclicGradRing.omegaAut, CyclicGradRing.uGen,
          CyclicGradRing.ofBase, CyclicGradRing.mul_p1, MvPolynomial.smul_eq_C_mul]
      · simp [uTK, tkZeroEquiv, omegaGraded, CyclicGradRing.omegaAut, CyclicGradRing.uGen,
          CyclicGradRing.ofBase, CyclicGradRing.mul_p2]
    · exact Subtype.ext (by
        change omegaGraded (CyclicGradRing.ofBase (H := FptSymbols.genericH) (MvPolynomial.X k) ^ 2) =
          1 * (CyclicGradRing.ofBase (H := FptSymbols.genericH) (MvPolynomial.X k) ^ 2)
        rw [one_mul, map_pow, omegaGraded_ofBase])
  rw [hmul, map_mul, AlgHom.commutes, ← Algebra.smul_def]

lemma secPullback_idOmegaU1_dehom (k : Fin 4) (P : MvPolynomial (Fin 4) R1) :
    secPullback idOmegaU1_comp_sU1xTK (le_of_eq (idOmegaU1_preimage_rectOpen k).symm) (dehom k P) =
      dehom k P := by
  have hhom : (secPullback idOmegaU1_comp_sU1xTK (le_of_eq (idOmegaU1_preimage_rectOpen k).symm)).toRingHom.comp
      (dehom k) = dehom k := by
    apply MvPolynomial.ringHom_ext
    · intro a; simp only [RingHom.comp_apply, dehom_C]; exact secPullback_idOmegaU1_fromR1 k a
    · intro j; simp only [RingHom.comp_apply, dehom_X]; exact secPullback_idOmegaU1_coordRect k j
  exact RingHom.congr_fun hhom P

end FptGysinBindP3

end

theorem solution : FptGysinBindP3.GysinBindP3OmegaTkBundle where
  awayι_comp_omegaTK := FptGysinBindP3.awayι_comp_omegaTK
  omegaTK_comp_sTK_P3 := FptGysinBindP3.omegaTK_comp_sTK_P3_geom
  omegaTK_preimage_tkOpen4 := FptGysinBindP3.omegaTK_preimage_tkOpen4
  secPullback_omegaTK_tkChart := FptGysinBindP3.secPullback_omegaTK_tkChart
  idOmegaU1_comp_ι := FptGysinBindP3.idOmegaU1_comp_ι
  idOmegaU1_comp_π₁ := FptGysinBindP3.idOmegaU1_comp_π₁
  idOmegaU1_comp_π₂ := FptGysinBindP3.idOmegaU1_comp_π₂
  idOmegaU1_comp_sU1xTK := FptGysinBindP3.idOmegaU1_comp_sU1xTK
  idOmegaU1_preimage_rectOpen := FptGysinBindP3.idOmegaU1_preimage_rectOpen
  secPullback_idOmegaU1_fromR1 := FptGysinBindP3.secPullback_idOmegaU1_fromR1
  secPullback_idOmegaU1_fromTK := FptGysinBindP3.secPullback_idOmegaU1_fromTK
  secPullback_idOmegaU1_coordRect := FptGysinBindP3.secPullback_idOmegaU1_coordRect
  secPullback_idOmegaU1_uRect := FptGysinBindP3.secPullback_idOmegaU1_uRect
  secPullback_idOmegaU1_dehom := FptGysinBindP3.secPullback_idOmegaU1_dehom
