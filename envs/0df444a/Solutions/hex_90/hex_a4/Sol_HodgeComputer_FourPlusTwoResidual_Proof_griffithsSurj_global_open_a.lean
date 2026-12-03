-- Prove2me | solution 1 for HodgeComputer.FourPlusTwoResidual.Proof.griffithsSurj_global_open_a
-- status  : ACCEPTED   (prove)
-- author  : @benediamond
-- created : 2026-12-02T18:40:27.931065+00:00
-- url     : https://prove2.me/submissions/1b74ec90-9872-4551-a78d-5309e4b8f06c

import Definitions.hex_31.hex_f6.Def_HodgeComputerFPT_GriffithsSurj_Global

set_option autoImplicit false

noncomputable section

open scoped BigOperators TensorProduct
open CategoryTheory AlgebraicGeometry Opposite TopologicalSpace
open MvPolynomial HodgeComputer.CechDeRham FptCyclicHomotopy FptResidueLaw FptMonomials FptSymbols

namespace FptGriffithsSurj

universe u

section GlobalOpenAProofs

variable {K : Type u} [Field K] [CharZero K]
variable {H : Poly4 K}

omit [CharZero K] in
private lemma secPullback_comp {X Y Z : Scheme.{u}} {sX : X ⟶ Spec (CommRingCat.of K)}
    {sY : Y ⟶ Spec (CommRingCat.of K)} {sZ : Z ⟶ Spec (CommRingCat.of K)}
    {f : X ⟶ Y} {g : Y ⟶ Z} (hf : f ≫ sY = sX) (hg : g ≫ sZ = sY)
    {U : X.Opens} {V : Y.Opens} {W : Z.Opens} (hUV : U ≤ f ⁻¹ᵁ V) (hVW : V ≤ g ⁻¹ᵁ W) :
    (secPullback hf hUV).comp (secPullback hg hVW) =
      secPullback (f := f ≫ g) (by rw [Category.assoc, hg, hf])
        (hUV.trans (Scheme.Hom.preimage_mono f hVW)) := by
  ext x
  have h : g.appLE W V hVW ≫ f.appLE V U hUV =
      (f ≫ g).appLE W U (hUV.trans (Scheme.Hom.preimage_mono f hVW)) :=
    Scheme.Hom.appLE_comp_appLE f g W V U hVW hUV
  exact congrArg (fun φ : Γ(Z, W) ⟶ Γ(X, U) => φ.hom x) h

omit [CharZero K] in
private lemma secRes_comp_secPullback {X Y : Scheme.{u}} {sX : X ⟶ Spec (CommRingCat.of K)}
    {sY : Y ⟶ Spec (CommRingCat.of K)} {f : X ⟶ Y} (hf : f ≫ sY = sX)
    {U U' : X.Opens} {V : Y.Opens} (hU : U' ≤ U) (hUV : U ≤ f ⁻¹ᵁ V) :
    (secRes sX hU).comp (secPullback hf hUV) = secPullback hf (hU.trans hUV) := by
  ext x
  change (f.appLE V U hUV ≫ X.presheaf.map (homOfLE hU).op).hom x =
    (f.appLE V U' (hU.trans hUV)).hom x
  rw [Scheme.Hom.appLE_map]

omit [CharZero K] in
private lemma secPullback_comp_secRes {X Y : Scheme.{u}} {sX : X ⟶ Spec (CommRingCat.of K)}
    {sY : Y ⟶ Spec (CommRingCat.of K)} {f : X ⟶ Y} (hf : f ≫ sY = sX)
    {U : X.Opens} {V V' : Y.Opens} (hV : V' ≤ V) (hUV : U ≤ f ⁻¹ᵁ V') :
    (secPullback hf hUV).comp (secRes sY hV) =
      secPullback hf (hUV.trans (Scheme.Hom.preimage_mono f hV)) := by
  ext x
  change (Y.presheaf.map (homOfLE hV).op ≫ f.appLE V' U hUV).hom x =
    (f.appLE V U (hUV.trans (Scheme.Hom.preimage_mono f hV))).hom x
  rw [Scheme.Hom.map_appLE]

omit [CharZero K] in
private lemma secPullback_id {X : Scheme.{u}} {sX : X ⟶ Spec (CommRingCat.of K)}
    (U : X.Opens) (hle : U ≤ 𝟙 X ⁻¹ᵁ U) :
    secPullback (f := 𝟙 X) (Category.id_comp sX) hle = AlgHom.id K (Sec sX U) := by
  ext x
  have hhom : (homOfLE hle : U ⟶ U) = 𝟙 U := Subsingleton.elim _ _
  change (𝟙 Γ(X, U) ≫ X.presheaf.map (homOfLE hle : U ⟶ U).op).hom x = x
  rw [hhom, op_id, X.presheaf.map_id, Category.id_comp]; rfl

lemma valToCubicLoc_mk (hH : H.IsHomogeneous 6) (n : ℕ) (x : CubicExt H)
    (hx : x ∈ cyclicGrading K H (n • 6)) :
    letI : GradedRing (cyclicGrading K H) := cyclicGradedRing K H hH
    valToCubicLoc hH
        (HomogeneousLocalization.Away.mk (cyclicGrading K H)
          ((ofBaseGraded K H).map_mem (mem_P3Grad_of_isHomog K hH)) n x hx) =
      ⟨(invH H) ^ n * toPolyLoc H x.p0, (invH H) ^ n * toPolyLoc H x.p1, (invH H) ^ n * toPolyLoc H x.p2⟩ := by
  let : GradedRing (cyclicGrading K H) := cyclicGradedRing K H hH
  let fBase : CubicExt H →ₐ[K] CubicExt (toPolyLoc H H) := CubicExt.map (toPolyLoc H)
  have hu : IsUnit (CubicExt.ofBase (K := K) (h := toPolyLoc H H) (toPolyLoc H H)) :=
    (isUnit_toPolyLoc_H H).map (CubicExt.ofBase (K := K) (h := toPolyLoc H H))
  have hHu : IsUnit (fBase.toRingHom (ofBaseGraded K H H)) := by
    have h1 : fBase (ofBaseGraded K H H) = CubicExt.ofBase (K := K) (h := toPolyLoc H H) (toPolyLoc H H) := by
      apply CubicExt.ext <;> simp [fBase, CubicExt.map, ofBaseGraded, CubicExt.ofBase]
    change IsUnit (fBase (ofBaseGraded K H H))
    rw [h1]; exact hu
  apply (hu.pow n).mul_right_cancel
  have hlift_H : ∀ y : CubicExt H,
      IsLocalization.Away.lift (ofBaseGraded K H H) hHu
        (algebraMap (CubicExt H) (Localization.Away (ofBaseGraded K H H)) y) = fBase y :=
    fun y => IsLocalization.Away.lift_eq (ofBaseGraded K H H) hHu y
  have hofH : fBase (ofBaseGraded K H H ^ n) = CubicExt.ofBase (K := K) (h := toPolyLoc H H) (toPolyLoc H H) ^ n := by
    rw [map_pow]; congr 1
    apply CubicExt.ext <;> simp [fBase, CubicExt.map, ofBaseGraded, CubicExt.ofBase]
  change IsLocalization.Away.lift (ofBaseGraded K H H) hHu
      (HomogeneousLocalization.Away.mk (cyclicGrading K H)
        ((ofBaseGraded K H).map_mem (mem_P3Grad_of_isHomog K hH)) n x hx).val *
      CubicExt.ofBase (K := K) (h := toPolyLoc H H) (toPolyLoc H H) ^ n = _
  have hcan : (HomogeneousLocalization.Away.mk (cyclicGrading K H)
        ((ofBaseGraded K H).map_mem (mem_P3Grad_of_isHomog K hH)) n x hx).val *
      algebraMap (CubicExt H) (Localization.Away (ofBaseGraded K H H)) (ofBaseGraded K H H ^ n) =
      algebraMap (CubicExt H) (Localization.Away (ofBaseGraded K H H)) x := by
    rw [HomogeneousLocalization.Away.val_mk, ← Localization.mk_one_eq_algebraMap,
        ← Localization.mk_one_eq_algebraMap, Localization.mk_mul, Localization.mk_eq_mk_iff,
        Localization.r_iff_exists]
    exact ⟨1, by simp only [OneMemClass.coe_one, one_mul, mul_one]; exact mul_comm x _⟩
  rw [← hofH, ← hlift_H (ofBaseGraded K H H ^ n), ← map_mul, hcan, hlift_H x, hlift_H, hofH, ← map_pow]
  have hcancel : ∀ a : PolyLoc H, (invH H) ^ n * a * (toPolyLoc H H) ^ n = a := fun a => by
    rw [mul_right_comm, ← mul_pow, invH_mul_toPolyLoc_H, one_pow, one_mul]
  apply CubicExt.ext <;>
    simp [fBase, CubicExt.map, CubicExt.ofBase, CubicExt.mul_p0, CubicExt.mul_p1, CubicExt.mul_p2, hcancel]

lemma openTHToCubicLoc_omega (hS : SmoothSextic K H) (ζ : K) (hζ : ζ ^ 2 + ζ + 1 = 0) :
    (openTHToCubicLoc hS.isHomog).comp (omegaOpenTHAlg hS ζ hζ) =
      (CubicExt.deckAut ζ (zeta_cube hζ)).toAlgHom.comp (openTHToCubicLoc hS.isHomog) := by
  let : GradedRing (cyclicGrading K H) := cyclicGradedRing K H hS.isHomog
  apply AlgHom.ext; intro s
  obtain ⟨z, rfl⟩ := (openTHAwayEquiv hS.isHomog).surjective s
  have hfix : omegaGraded K H ζ hζ (ofBaseGraded K H H) = ofBaseGraded K H H :=
    omegaGraded_ofBaseGraded K H ζ hζ H
  have hdeg := (ofBaseGraded K H).map_mem (mem_P3Grad_of_isHomog K hS.isHomog)
  have hmap := projBasicOpenSecEquiv_map (tkZeroEquiv K H) (tkZeroEquiv K H)
    (omegaGraded K H ζ hζ)
    (irrelevant_le_map_of_graded_bij (omegaGraded K H ζ hζ) (omegaGraded_bijective K H ζ hζ))
    (omegaGraded_zeroEquiv K H ζ hζ)
    (omegaTK_comp_sT K H hS.isHomog ζ hζ) hdeg (by omega)
    (Proj.map_preimage_basicOpen _ _ _).ge z
  have hcast := projBasicOpenSecEquiv_awayEquivOfEq (tkZeroEquiv K H)
    hdeg ((omegaGraded K H ζ hζ).map_mem hdeg) (by omega) hfix.symm
    ((awayEquivOfEq (𝒜 := cyclicGrading K H) hfix).toRingHom
      (projAwayMapGraded (tkZeroEquiv K H) (tkZeroEquiv K H) (omegaGraded K H ζ hζ)
        (omegaGraded_zeroEquiv K H ζ hζ) (ofBaseGraded K H H) z))
  have hcast_id : (awayEquivOfEq (𝒜 := cyclicGrading K H) hfix.symm)
      ((awayEquivOfEq (𝒜 := cyclicGrading K H) hfix).toRingHom
        (projAwayMapGraded (tkZeroEquiv K H) (tkZeroEquiv K H) (omegaGraded K H ζ hζ)
          (omegaGraded_zeroEquiv K H ζ hζ) (ofBaseGraded K H H) z)) =
      projAwayMapGraded (tkZeroEquiv K H) (tkZeroEquiv K H) (omegaGraded K H ζ hζ)
        (omegaGraded_zeroEquiv K H ζ hζ) (ofBaseGraded K H H) z := by
    have haux : ∀ {a b : CubicExt H} (hab : a = b) (w : HomogeneousLocalization.Away (cyclicGrading K H) a),
        (awayEquivOfEq (𝒜 := cyclicGrading K H) hab.symm)
          ((awayEquivOfEq (𝒜 := cyclicGrading K H) hab).toRingHom w) = w := by
      intro a b hab; subst hab; intro w; rfl
    exact haux hfix _
  rw [hcast_id] at hcast
  have hω_sec : omegaOpenTHAlg hS ζ hζ (openTHAwayEquiv hS.isHomog z) =
      openTHAwayEquiv hS.isHomog
        ((awayEquivOfEq (𝒜 := cyclicGrading K H) hfix).toRingHom
          (projAwayMapGraded (tkZeroEquiv K H) (tkZeroEquiv K H) (omegaGraded K H ζ hζ)
            (omegaGraded_zeroEquiv K H ζ hζ) (ofBaseGraded K H H) z)) := by
    let y1 : Sec (sT K H hS.isHomog) (Proj.basicOpen (cyclicGrading K H) (ofBaseGraded K H H)) :=
      projBasicOpenSecEquiv (tkZeroEquiv K H) hdeg (by omega) z
    let y2 : Sec (sT K H hS.isHomog) (Proj.basicOpen (cyclicGrading K H) (ofBaseGraded K H H)) :=
      projBasicOpenSecEquiv (tkZeroEquiv K H) hdeg (by omega)
        ((awayEquivOfEq (𝒜 := cyclicGrading K H) hfix).toRingHom
          (projAwayMapGraded (tkZeroEquiv K H) (tkZeroEquiv K H) (omegaGraded K H ζ hζ)
            (omegaGraded_zeroEquiv K H ζ hζ) (ofBaseGraded K H H) z))
    have hle_ω : Proj.basicOpen (cyclicGrading K H) (omegaGraded K H ζ hζ (ofBaseGraded K H H)) ≤
        omegaTK K H hS.isHomog ζ hζ ⁻¹ᵁ Proj.basicOpen (cyclicGrading K H) (ofBaseGraded K H H) :=
      (Proj.map_preimage_basicOpen _ _ _).ge
    have hcast' : secPullback (omegaTK_comp_sT K H hS.isHomog ζ hζ) hle_ω y1 =
        secRes (sT K H hS.isHomog) (le_of_eq (congrArg (Proj.basicOpen (cyclicGrading K H)) hfix.symm.symm)) y2 :=
      hmap.trans hcast
    have h1 := congrArg (secRes (sT K H hS.isHomog)
      (le_of_eq ((openTH_eq_basicOpen hS.isHomog).trans (congrArg (Proj.basicOpen (cyclicGrading K H)) hfix.symm)))) hcast'
    have hcomp_L : (secPullback (omegaTK_comp_sT K H hS.isHomog ζ hζ)
        (by rw [openTH_eq_basicOpen hS.isHomog, omegaTK, Proj.map_preimage_basicOpen, omegaGraded_ofBaseGraded])).comp
        (secRes (sT K H hS.isHomog) (le_of_eq (openTH_eq_basicOpen hS.isHomog))) =
        (secRes (sT K H hS.isHomog)
          (le_of_eq ((openTH_eq_basicOpen hS.isHomog).trans (congrArg (Proj.basicOpen (cyclicGrading K H)) hfix.symm)))).comp
        (secPullback (omegaTK_comp_sT K H hS.isHomog ζ hζ) hle_ω) := by
      rw [secPullback_comp_secRes, secRes_comp_secPullback]
    have hcomp_R : (secRes (sT K H hS.isHomog)
        (le_of_eq ((openTH_eq_basicOpen hS.isHomog).trans (congrArg (Proj.basicOpen (cyclicGrading K H)) hfix.symm)))).comp
        (secRes (sT K H hS.isHomog) (le_of_eq (congrArg (Proj.basicOpen (cyclicGrading K H)) hfix.symm.symm))) =
        secRes (sT K H hS.isHomog) (le_of_eq (openTH_eq_basicOpen hS.isHomog)) :=
      secRes_comp _ _ _
    exact ((congrArg (fun φ => φ y1) hcomp_L).trans h1).trans (congrArg (fun φ => φ y2) hcomp_R)
  change valToCubicLoc hS.isHomog ((openTHAwayEquiv hS.isHomog).symm (omegaOpenTHAlg hS ζ hζ (openTHAwayEquiv hS.isHomog z))) =
    CubicExt.deckAut ζ (zeta_cube hζ) (valToCubicLoc hS.isHomog ((openTHAwayEquiv hS.isHomog).symm (openTHAwayEquiv hS.isHomog z)))
  rw [hω_sec]
  erw [AlgEquiv.symm_apply_apply, AlgEquiv.symm_apply_apply]
  obtain ⟨n, x, hx, rfl⟩ := z.mk_surjective (cyclicGrading K H) hdeg
  have hmk_ω : (awayEquivOfEq (𝒜 := cyclicGrading K H) hfix).toRingHom
      (projAwayMapGraded (tkZeroEquiv K H) (tkZeroEquiv K H) (omegaGraded K H ζ hζ)
        (omegaGraded_zeroEquiv K H ζ hζ) (ofBaseGraded K H H)
        (HomogeneousLocalization.Away.mk (cyclicGrading K H) hdeg n x hx)) =
      HomogeneousLocalization.Away.mk (cyclicGrading K H) hdeg n (omegaGraded K H ζ hζ x)
        ((omegaGraded K H ζ hζ).map_mem hx) := by
    apply HomogeneousLocalization.val_injective
    have hcast_mk : ∀ {a b : CubicExt H} (hab : a = b) (ha : a ∈ cyclicGrading K H 6)
        (hb : b ∈ cyclicGrading K H 6) (y : CubicExt H) (hy : y ∈ cyclicGrading K H (n • 6)),
        (awayEquivOfEq (𝒜 := cyclicGrading K H) hab).toRingHom
          (HomogeneousLocalization.Away.mk (cyclicGrading K H) ha n y hy) =
          HomogeneousLocalization.Away.mk (cyclicGrading K H) hb n y hy := by
      intro a b hab; subst hab; intro _ _ _ _; rfl
    have hproj : projAwayMapGraded (tkZeroEquiv K H) (tkZeroEquiv K H) (omegaGraded K H ζ hζ)
        (omegaGraded_zeroEquiv K H ζ hζ) (ofBaseGraded K H H)
        (HomogeneousLocalization.Away.mk (cyclicGrading K H) hdeg n x hx) =
        HomogeneousLocalization.Away.mk (cyclicGrading K H) ((omegaGraded K H ζ hζ).map_mem hdeg) n
          (omegaGraded K H ζ hζ x) ((omegaGraded K H ζ hζ).map_mem hx) := by
      apply HomogeneousLocalization.val_injective
      rw [val_projAwayMapGraded, HomogeneousLocalization.Away.val_mk]; rfl
    rw [hproj, hcast_mk hfix ((omegaGraded K H ζ hζ).map_mem hdeg) hdeg]
  rw [hmk_ω, valToCubicLoc_mk, valToCubicLoc_mk]
  apply CubicExt.ext <;>
    simp [omegaGraded, CubicExt.deckAut, map_smul]

end GlobalOpenAProofs

end FptGriffithsSurj

end

universe u

theorem solution : FptGriffithsSurj.GriffithsGlobalOpenAProp.{u} where
  valToCubicLoc_mk := @FptGriffithsSurj.valToCubicLoc_mk.{u}
  openTHToCubicLoc_omega := @FptGriffithsSurj.openTHToCubicLoc_omega.{u}
