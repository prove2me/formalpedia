-- Prove2me | solution 1 for HodgeComputer.FourPlusTwoResidual.Proof.gysinBindCup_main
-- status  : ACCEPTED   (prove)
-- author  : @benediamond
-- created : 2026-12-02T19:02:08.723512+00:00
-- url     : https://prove2.me/submissions/a14d11d2-b5c1-4aaf-a3da-5adb4c8d7aa4

import Definitions.hex_49.hex_0b.Def_HodgeComputerFPT_GysinBindCup_MainPre
import Theorems.hex_86.hex_b8.Thm_HodgeComputer_FourPlusTwoResidual_Proof_gysinBindCup_cup_id
import Theorems.hex_a0.hex_e8.Thm_HodgeComputer_FourPlusTwoResidual_Proof_gysinBindCup_gysin_part
import Theorems.hex_c3.hex_c5.Thm_HodgeComputer_FourPlusTwoResidual_Proof_gysinBindCup_omega_part

set_option autoImplicit false

noncomputable section

namespace FptGysinBindCup

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
open FptSymbols FptMonomials FptNormContactSeed FptNormContactMap
open HodgeComputer.CechDeRham FptCech FptGysinClass FptGysinBindAlg FptGysinBindChart
open FptCechOmegaLift hiding wt5 wt5_le_two
open scoped BigOperators

private lemma cechCup_gysin80_omega80_add_totD_beta80 :
    cechCup sU1xTK cov80 4 3 gysin80 omega80 +
        (cechDeRhamBicomplex sU1xTK cov80).totD 6 beta80 =
      (refinementMap sU1xTK cov20 cov80 ρ80_20 hρ80_20).f (Int.ofNat 7) lambda3Cocycle :=
  HodgeComputer.FourPlusTwoResidual.Proof.gysinBindCup_cup_id.cechCup_gysin80_omega80_add_totD_beta80
private lemma gysin80_closed : (cechDeRhamBicomplex sU1xTK cov80).totD 4 gysin80 = 0 :=
  HodgeComputer.FourPlusTwoResidual.Proof.gysinBindCup_gysin_part.gysin80_closed
private lemma gysinClassM'_eq_gysin80 :
    H_dR_support_to_H_dR (rfl : WM'_open.ι ≫ sU1xTK = sWM') ⟨cov24⟩ ⟨covWM'⟩ 4 gysinClassM' =
      H_dR_equiv sU1xTK ⟨cov24⟩ cov80 4
        ((cechDeRhamComplex sU1xTK cov80).mkH 4 gysin80 gysin80_closed) :=
  HodgeComputer.FourPlusTwoResidual.Proof.gysinBindCup_gysin_part.gysinClassM'_eq_gysin80
private lemma omega80_closed : (cechDeRhamBicomplex sU1xTK cov80).totD 3 omega80 = 0 :=
  HodgeComputer.FourPlusTwoResidual.Proof.gysinBindCup_omega_part.omega80_closed
private lemma pullback_omegaR_eq_omega80 :
    H_dR_pullback prodDataU1xTK.h₂ ⟨cov24⟩ hTK_cov 3 omegaR_TK =
      H_dR_equiv sU1xTK ⟨cov24⟩ cov80 3
        ((cechDeRhamComplex sU1xTK cov80).mkH 3 omega80 omega80_closed) :=
  HodgeComputer.FourPlusTwoResidual.Proof.gysinBindCup_omega_part.pullback_omegaR_eq_omega80

private lemma KChainMap_totD_apply_zero {L : Type} [CommRing L] {C D : KBicomplex.{0, 0} L}
    (F : KChainMap C.tot D.tot) (n : ℕ) (x : C.totObj n) (hx : C.totD n x = 0) :
    D.totD n (F.f (Int.ofNat n) x) = 0 := by
  let x' : C.tot.obj (Int.ofNat n) := x
  have hcomm := LinearMap.congr_fun (F.comm (Int.ofNat n)) x'
  change (D.tot.d (Int.ofNat n) ∘ₗ F.f (Int.ofNat n)) x' = 0
  rw [hcomm, LinearMap.comp_apply]
  have hx' : C.tot.d (Int.ofNat n) x' = 0 := hx
  rw [hx', map_zero]

private lemma tot_mem_boundaries_of_totD {L : Type} [CommRing L] {C : KBicomplex.{0, 0} L}
    {n : ℕ} (b : C.totObj n) :
    (C.totD n b : C.tot.obj (Int.ofNat (n + 1))) ∈ C.tot.boundaries (Int.ofNat (n + 1)) := by
  have hsub : Int.ofNat (n + 1) - 1 = Int.ofNat n := Int.add_sub_cancel (Int.ofNat n) 1
  have haux : ∀ (i : ℤ) (hi : i = Int.ofNat n) (heq : i + 1 = Int.ofNat (n + 1)),
      ∃ z : C.tot.obj i, C.tot.dEq heq z = C.totD n b := by
    intro i hi heq; subst hi; exact ⟨b, rfl⟩
  exact haux (Int.ofNat (n + 1) - 1) hsub (sub_add_cancel _ _)

private lemma mkH_eq_of_add_totD {L : Type} [CommRing L] {C : KBicomplex.{0, 0} L} {n : ℕ}
    {x y : C.totObj (n + 1)} (hx : C.totD (n + 1) x = 0) (hy : C.totD (n + 1) y = 0)
    (b : C.totObj n) (h : x + C.totD n b = y) :
    C.tot.mkH (Int.ofNat (n + 1)) x hx = C.tot.mkH (Int.ofNat (n + 1)) y hy := by
  let x' : C.tot.obj (Int.ofNat (n + 1)) := x
  let y' : C.tot.obj (Int.ofNat (n + 1)) := y
  have hx' : C.tot.d (Int.ofNat (n + 1)) x' = 0 := hx
  have hy' : C.tot.d (Int.ofNat (n + 1)) y' = 0 := hy
  change C.tot.mkH (Int.ofNat (n + 1)) x' hx' = C.tot.mkH (Int.ofNat (n + 1)) y' hy'
  rw [KComplex.mkH_eq_mkH_iff]
  have hxy : x' - y' = C.totD n (-b) := by
    change x - y = C.totD n (-b)
    rw [map_neg, ← h]
    abel
  rw [hxy]
  exact tot_mem_boundaries_of_totD (-b)

private lemma H_dR_equiv_refinement_mkH {L : Type} [CommRing L] {X : Scheme.{0}} [X.IsSeparated]
    {sX : X ⟶ Spec (CommRingCat.of L)} (hX : Nonempty (FinAffineCover X))
    (U V : FinAffineCover X) (ρ : Fin V.m → Fin U.m) (hρ : ∀ i, V.open_ i ≤ U.open_ (ρ i))
    (n : ℕ) (x : (cechDeRhamBicomplex sX U).totObj n)
    (hx : (cechDeRhamBicomplex sX U).totD n x = 0)
    (y : (cechDeRhamBicomplex sX V).totObj n)
    (hy : y = (refinementMap sX U V ρ hρ).f (Int.ofNat n) x)
    (hfy : (cechDeRhamBicomplex sX V).totD n y = 0) :
    H_dR_equiv sX hX V (Int.ofNat n) ((cechDeRhamComplex sX V).mkH (Int.ofNat n) y hfy) =
      H_dR_equiv sX hX U (Int.ofNat n) ((cechDeRhamComplex sX U).mkH (Int.ofNat n) x hx) := by
  subst hy
  have h1 := LinearEquiv.congr_fun (H_dR_equiv_comp_coverIso sX hX U V (Int.ofNat n))
    ((cechDeRhamComplex sX U).mkH (Int.ofNat n) x hx)
  refine Eq.trans ?_ h1
  simp only [LinearEquiv.trans_apply]
  congr 1
  exact (KChainMap.mapH_mkH (refinementMap sX U V ρ hρ) (Int.ofNat n) x hx).symm.trans
    (LinearMap.congr_fun (refinementMap_mapH_eq_coverIso sX U V ρ hρ (Int.ofNat n))
      ((cechDeRhamComplex sX U).mkH (Int.ofNat n) x hx))

private lemma pullback_comp_mkH_dR_eq {L : Type} [CommRing L] {X Y Z : Scheme.{0}}
    (hXsep : X.IsSeparated) (hYsep : Y.IsSeparated) (hZsep : Z.IsSeparated)
    {sX : X ⟶ Spec (CommRingCat.of L)} {sY : Y ⟶ Spec (CommRingCat.of L)}
    {sZ : Z ⟶ Spec (CommRingCat.of L)}
    {f : X ⟶ Y} {g : Y ⟶ Z} (hf : f ≫ sY = sX) (hg : g ≫ sZ = sY)
    (hX : Nonempty (FinAffineCover X)) (hY : Nonempty (FinAffineCover Y))
    (hZ : Nonempty (FinAffineCover Z))
    (U : FinAffineCover X) (V : FinAffineCover Z)
    (ρ : Fin U.m → Fin V.m) (hρ : ∀ i, U.open_ i ≤ (f ≫ g) ⁻¹ᵁ V.open_ (ρ i))
    (n : ℕ) (x : (cechDeRhamBicomplex sZ V).totObj n)
    (hx : (cechDeRhamBicomplex sZ V).totD n x = 0)
    (hfx : (cechDeRhamBicomplex sX U).totD n
      ((pullbackChainMap (show (f ≫ g) ≫ sZ = sX by rw [Category.assoc, hg, hf]) U V ρ hρ).f
        (Int.ofNat n) x) = 0) :
    @H_dR_pullback L _ X Y hXsep hYsep sX sY f hf hX hY (Int.ofNat n)
        (applyPullback hYsep hZsep hg hY hZ (Int.ofNat n)
          (H_dR_equiv sZ hZ V (Int.ofNat n) ((cechDeRhamComplex sZ V).mkH (Int.ofNat n) x hx))) =
      H_dR_equiv sX hX U (Int.ofNat n) ((cechDeRhamComplex sX U).mkH (Int.ofNat n)
        ((pullbackChainMap (show (f ≫ g) ≫ sZ = sX by rw [Category.assoc, hg, hf]) U V ρ hρ).f
          (Int.ofNat n) x) hfx) := by
  rw [applyPullback_eq]
  have hcomp := (LinearMap.congr_fun
    (@H_dR_pullback_comp L _ X Y Z hXsep hYsep hZsep sX sY sZ f g hf hg hX hY hZ (Int.ofNat n))
    (H_dR_equiv sZ hZ V (Int.ofNat n) ((cechDeRhamComplex sZ V).mkH (Int.ofNat n) x hx))).symm
  rw [LinearMap.comp_apply] at hcomp
  rw [hcomp, @H_dR_pullback_eq_pullbackChainMap L _ X Z hXsep hZsep sX sZ (f ≫ g)
    (show (f ≫ g) ≫ sZ = sX by rw [Category.assoc, hg, hf]) hX hZ U V ρ hρ (Int.ofNat n)]
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply]
  rfl

private lemma H_dR_cup_mkH_add_totD {L : Type} [CommRing L] {X : Scheme.{0}} [X.IsSeparated]
    {sX : X ⟶ Spec (CommRingCat.of L)} (hX : Nonempty (FinAffineCover X))
    (U : FinAffineCover X) (m n : ℕ)
    (x : (cechDeRhamBicomplex sX U).totObj m) (hx : (cechDeRhamBicomplex sX U).totD m x = 0)
    (y : (cechDeRhamBicomplex sX U).totObj (n + 1))
    (hy : (cechDeRhamBicomplex sX U).totD (n + 1) y = 0)
    (z : (cechDeRhamBicomplex sX U).totObj (m + (n + 1)))
    (hz : (cechDeRhamBicomplex sX U).totD (m + (n + 1)) z = 0)
    (b : (cechDeRhamBicomplex sX U).totObj (m + n))
    (hrel : cechCup sX U m (n + 1) x y + (cechDeRhamBicomplex sX U).totD (m + n) b = z) :
    H_dR_cup sX hX m (n + 1)
        (H_dR_equiv sX hX U (Int.ofNat m) ((cechDeRhamComplex sX U).mkH (Int.ofNat m) x hx))
        (H_dR_equiv sX hX U (Int.ofNat (n + 1)) ((cechDeRhamComplex sX U).mkH (Int.ofNat (n + 1)) y hy)) =
      H_dR_equiv sX hX U (Int.ofNat (m + (n + 1)))
        ((cechDeRhamComplex sX U).mkH (Int.ofNat (m + (n + 1))) z hz) := by
  have hcup : (cechDeRhamBicomplex sX U).totD (m + (n + 1)) (cechCup sX U m (n + 1) x y) = 0 := by
    rw [cechCup_totD, hx, hy, map_zero, LinearMap.zero_apply, map_zero, map_zero, smul_zero, add_zero]
  rw [H_dR_cup_eq_cechCupH sX hX U m (n + 1)]
  simp only [LinearEquiv.symm_apply_apply]
  congr 1
  rw [cechCupH_mkH]
  exact mkH_eq_of_add_totD (C := cechDeRhamBicomplex sX U) (n := m + n) hcup hz b hrel

private lemma H_dR_equiv_refinement_mkH4 {L : Type} [CommRing L] {X : Scheme.{0}} [X.IsSeparated]
    {sX : X ⟶ Spec (CommRingCat.of L)} (hX : Nonempty (FinAffineCover X))
    (U V : FinAffineCover X) (ρ : Fin V.m → Fin U.m) (hρ : ∀ i, V.open_ i ≤ U.open_ (ρ i))
    (x : (cechDeRhamBicomplex sX U).totObj 4)
    (hx : (cechDeRhamBicomplex sX U).totD 4 x = 0)
    (y : (cechDeRhamBicomplex sX V).totObj 4)
    (hy : y = (refinementMap sX U V ρ hρ).f (Int.ofNat 4) x)
    (hfy : (cechDeRhamBicomplex sX V).totD 4 y = 0) :
    H_dR_equiv sX hX V 4 ((cechDeRhamComplex sX V).mkH 4 y hfy) =
      H_dR_equiv sX hX U 4 ((cechDeRhamComplex sX U).mkH 4 x hx) :=
  H_dR_equiv_refinement_mkH hX U V ρ hρ 4 x hx y hy hfy

private lemma H_dR_equiv_refinement_mkH7 {L : Type} [CommRing L] {X : Scheme.{0}} [X.IsSeparated]
    {sX : X ⟶ Spec (CommRingCat.of L)} (hX : Nonempty (FinAffineCover X))
    (U V : FinAffineCover X) (ρ : Fin V.m → Fin U.m) (hρ : ∀ i, V.open_ i ≤ U.open_ (ρ i))
    (x : (cechDeRhamBicomplex sX U).totObj 7)
    (hx : (cechDeRhamBicomplex sX U).totD 7 x = 0)
    (y : (cechDeRhamBicomplex sX V).totObj 7)
    (hy : y = (refinementMap sX U V ρ hρ).f (Int.ofNat 7) x)
    (hfy : (cechDeRhamBicomplex sX V).totD 7 y = 0) :
    H_dR_equiv sX hX V 7 ((cechDeRhamComplex sX V).mkH 7 y hfy) =
      H_dR_equiv sX hX U 7 ((cechDeRhamComplex sX U).mkH 7 x hx) :=
  H_dR_equiv_refinement_mkH hX U V ρ hρ 7 x hx y hy hfy

private lemma omegaR_class_eq_mkH_dR_three {L : Type} [Field L] {H P4 : MvPolynomial (Fin 4) L}
    (hH : H.IsHomogeneous 6) (hP4 : P4.IsHomogeneous 4)
    (h6 : IsUnit (6 : L)) (hSmooth : ∀ k : Fin 4, ∃ N : ℕ, MvPolynomial.X k ^ N ∈
      Ideal.span (Set.range fun j : Fin 4 => MvPolynomial.pderiv j H)) :
    omegaR_class hH hP4 h6 hSmooth =
      mkH_dR_three (sTH hH) (cov16 hH h6 hSmooth) ⟨cov16 hH h6 hSmooth⟩
        (omegaR_cochain hH hP4 h6 hSmooth) (omegaR_cochain_closed hH hP4 h6 hSmooth) := rfl

private lemma pullback_comp_mkH_dR_three {L : Type} [Field L] {X Y Z : Scheme.{0}}
    (hXsep : X.IsSeparated) (hYsep : Y.IsSeparated) (hZsep : Z.IsSeparated)
    {sX : X ⟶ Spec (CommRingCat.of L)} {sY : Y ⟶ Spec (CommRingCat.of L)}
    {sZ : Z ⟶ Spec (CommRingCat.of L)}
    {f : X ⟶ Y} {g : Y ⟶ Z} (hf : f ≫ sY = sX) (hg : g ≫ sZ = sY)
    (hX : Nonempty (FinAffineCover X)) (hY : Nonempty (FinAffineCover Y))
    (hZ : Nonempty (FinAffineCover Z))
    (U : FinAffineCover X) (V V' : FinAffineCover Z) (hV : V = V')
    (ρ : Fin U.m → Fin V'.m) (hρ : ∀ i, U.open_ i ≤ (f ≫ g) ⁻¹ᵁ V'.open_ (ρ i))
    (x : (cechDeRhamBicomplex sZ V).totObj 3)
    (hx : (cechDeRhamBicomplex sZ V).totD 3 x = 0)
    (x' : (cechDeRhamBicomplex sZ V').totObj 3)
    (hx' : hV ▸ x = x')
    (w : H_dR sZ hZ 3)
    (hw : w = @mkH_dR_three L _ Z hZsep sZ V hZ x hx)
    (y : (cechDeRhamBicomplex sX U).totObj 3)
    (hy : y = (pullbackChainMap (show (f ≫ g) ≫ sZ = sX by rw [Category.assoc, hg, hf]) U V' ρ hρ).f
      (Int.ofNat 3) x')
    (hfy : (cechDeRhamBicomplex sX U).totD 3 y = 0) :
    @H_dR_pullback L _ X Y hXsep hYsep sX sY f hf hX hY 3
        (applyPullback hYsep hZsep hg hY hZ 3 w) =
      H_dR_equiv sX hX U 3 ((cechDeRhamComplex sX U).mkH 3 y hfy) := by
  subst hV; subst hx'; subst hw; subst hy
  rw [applyPullback_eq]
  have hcomp := (LinearMap.congr_fun
    (@H_dR_pullback_comp L _ X Y Z hXsep hYsep hZsep sX sY sZ f g hf hg hX hY hZ 3)
    (@mkH_dR_three L _ Z hZsep sZ V hZ x hx)).symm
  rw [LinearMap.comp_apply] at hcomp
  rw [hcomp, @H_dR_pullback_eq_pullbackChainMap L _ X Z hXsep hZsep sX sZ (f ≫ g)
    (show (f ≫ g) ≫ sZ = sX by rw [Category.assoc, hg, hf]) hX hZ U V ρ hρ 3]
  change H_dR_equiv sX hX U 3 ((pullbackChainMap _ U V ρ hρ).mapH 3
      ((H_dR_equiv sZ hZ V 3).symm (H_dR_equiv sZ hZ V 3 ((cechDeRhamComplex sZ V).mkH 3 x hx)))) = _
  rw [LinearEquiv.symm_apply_apply]
  rfl

private lemma H_dR_cup_mkH_add_totD_4_3 {L : Type} [CommRing L] {X : Scheme.{0}} [X.IsSeparated]
    {sX : X ⟶ Spec (CommRingCat.of L)} (hX : Nonempty (FinAffineCover X))
    (U : FinAffineCover X)
    (x : (cechDeRhamBicomplex sX U).totObj 4) (hx : (cechDeRhamBicomplex sX U).totD 4 x = 0)
    (y : (cechDeRhamBicomplex sX U).totObj 3) (hy : (cechDeRhamBicomplex sX U).totD 3 y = 0)
    (z : (cechDeRhamBicomplex sX U).totObj 7) (hz : (cechDeRhamBicomplex sX U).totD 7 z = 0)
    (b : (cechDeRhamBicomplex sX U).totObj 6)
    (hrel : cechCup sX U 4 3 x y + (cechDeRhamBicomplex sX U).totD 6 b = z) :
    H_dR_cup sX hX 4 3
        (H_dR_equiv sX hX U 4 ((cechDeRhamComplex sX U).mkH 4 x hx))
        (H_dR_equiv sX hX U 3 ((cechDeRhamComplex sX U).mkH 3 y hy)) =
      H_dR_equiv sX hX U 7 ((cechDeRhamComplex sX U).mkH 7 z hz) :=
  H_dR_cup_mkH_add_totD hX U 4 2 x hx y hy z hz b hrel

theorem gysinClassM'_cup_omegaR_eq_bridge6Cocycle :
    H_dR_cup sU1xTK ⟨cov24⟩ 4 3
        (H_dR_support_to_H_dR (rfl : WM'_open.ι ≫ sU1xTK = sWM') ⟨cov24⟩ ⟨covWM'⟩ 4 gysinClassM')
        (H_dR_pullback prodDataU1xTK.h₂ ⟨cov24⟩ hTK_cov 3 omegaR_TK) =
      H_dR_equiv sU1xTK ⟨cov24⟩ cov24 7
        ((cechDeRhamComplex sU1xTK cov24).mkH 7 bridge6Cocycle bridge6Cocycle_closed) := by
  have hlam20_closed : (cechDeRhamBicomplex sU1xTK cov20).totD 7 lambda3Cocycle = 0 := by
    have hd_ref : (cechDeRhamBicomplex sU1xTK cov20).totD 7
        ((refinementMap sU1xTK cov24 cov20 ρ20 hρ20).f 7 bridge6Cocycle) = 0 :=
      KChainMap_totD_apply_zero (refinementMap sU1xTK cov24 cov20 ρ20 hρ20) 7
        bridge6Cocycle bridge6Cocycle_closed
    have hd2 : (cechDeRhamBicomplex sU1xTK cov20).totD 7
        ((cechDeRhamBicomplex sU1xTK cov20).totD 6 mu2Cochain) = 0 :=
      LinearMap.congr_fun ((cechDeRhamBicomplex sU1xTK cov20).totD_comp_totD 6) mu2Cochain
    rw [bridge6Cocycle_restrict_cov20, map_add, hd2, add_zero] at hd_ref
    exact hd_ref
  have hlam80_closed : (cechDeRhamBicomplex sU1xTK cov80).totD 7
      ((refinementMap sU1xTK cov20 cov80 ρ80_20 hρ80_20).f (Int.ofNat 7) lambda3Cocycle) = 0 :=
    KChainMap_totD_apply_zero (refinementMap sU1xTK cov20 cov80 ρ80_20 hρ80_20) 7
      lambda3Cocycle hlam20_closed
  have hstep1 :
      H_dR_cup sU1xTK ⟨cov24⟩ 4 3
          (H_dR_support_to_H_dR (rfl : WM'_open.ι ≫ sU1xTK = sWM') ⟨cov24⟩ ⟨covWM'⟩ 4 gysinClassM')
          (H_dR_pullback prodDataU1xTK.h₂ ⟨cov24⟩ hTK_cov 3 omegaR_TK) =
        H_dR_equiv sU1xTK ⟨cov24⟩ cov80 7
          ((cechDeRhamComplex sU1xTK cov80).mkH 7
            ((refinementMap sU1xTK cov20 cov80 ρ80_20 hρ80_20).f (Int.ofNat 7) lambda3Cocycle) hlam80_closed) := by
    rw [gysinClassM'_eq_gysin80, pullback_omegaR_eq_omega80]
    exact H_dR_cup_mkH_add_totD_4_3 ⟨cov24⟩ cov80 gysin80 gysin80_closed omega80 omega80_closed
      ((refinementMap sU1xTK cov20 cov80 ρ80_20 hρ80_20).f (Int.ofNat 7) lambda3Cocycle) hlam80_closed
      beta80 cechCup_gysin80_omega80_add_totD_beta80
  have hstep2 :
      H_dR_equiv sU1xTK ⟨cov24⟩ cov80 7
          ((cechDeRhamComplex sU1xTK cov80).mkH 7
            ((refinementMap sU1xTK cov20 cov80 ρ80_20 hρ80_20).f (Int.ofNat 7) lambda3Cocycle) hlam80_closed) =
        H_dR_equiv sU1xTK ⟨cov24⟩ cov20 7
          ((cechDeRhamComplex sU1xTK cov20).mkH 7 lambda3Cocycle hlam20_closed) :=
    H_dR_equiv_refinement_mkH7 ⟨cov24⟩ cov20 cov80 ρ80_20 hρ80_20 lambda3Cocycle hlam20_closed _ rfl hlam80_closed
  have hstep3 :
      H_dR_equiv sU1xTK ⟨cov24⟩ cov20 7
          ((cechDeRhamComplex sU1xTK cov20).mkH 7 lambda3Cocycle hlam20_closed) =
        H_dR_equiv sU1xTK ⟨cov24⟩ cov24 7
          ((cechDeRhamComplex sU1xTK cov24).mkH 7 bridge6Cocycle bridge6Cocycle_closed) := by
    have href20_closed : (cechDeRhamBicomplex sU1xTK cov20).totD 7
        ((refinementMap sU1xTK cov24 cov20 ρ20 hρ20).f (Int.ofNat 7) bridge6Cocycle) = 0 :=
      KChainMap_totD_apply_zero (refinementMap sU1xTK cov24 cov20 ρ20 hρ20) 7
        bridge6Cocycle bridge6Cocycle_closed
    have hlam_eq :
        (cechDeRhamComplex sU1xTK cov20).mkH 7 lambda3Cocycle hlam20_closed =
          (cechDeRhamComplex sU1xTK cov20).mkH 7
            ((refinementMap sU1xTK cov24 cov20 ρ20 hρ20).f (Int.ofNat 7) bridge6Cocycle) href20_closed :=
      mkH_eq_of_add_totD (C := cechDeRhamBicomplex sU1xTK cov20) (n := 6)
        hlam20_closed href20_closed mu2Cochain bridge6Cocycle_restrict_cov20.symm
    rw [hlam_eq]
    exact H_dR_equiv_refinement_mkH7 ⟨cov24⟩ cov24 cov20 ρ20 hρ20
      bridge6Cocycle bridge6Cocycle_closed _ rfl href20_closed
  exact hstep1.trans (hstep2.trans hstep3)

end FptGysinBindCup

end

theorem solution :
    HodgeComputer.CechDeRham.H_dR_cup FptGysinClass.sU1xTK ⟨FptGysinBindChart.cov24⟩ 4 3
        (HodgeComputer.CechDeRham.H_dR_support_to_H_dR
          (rfl : CategoryTheory.CategoryStruct.comp FptGysinClass.WM'_open.ι FptGysinClass.sU1xTK = FptGysinClass.sWM')
          ⟨FptGysinBindChart.cov24⟩ ⟨FptGysinClass.covWM'⟩ 4 FptGysinClass.gysinClassM')
        (HodgeComputer.CechDeRham.H_dR_pullback FptGysinClass.prodDataU1xTK.h₂
          ⟨FptGysinBindChart.cov24⟩ FptCechOmegaLift.hTK_cov 3 FptCechOmegaLift.omegaR_TK) =
      HodgeComputer.CechDeRham.H_dR_equiv FptGysinClass.sU1xTK ⟨FptGysinBindChart.cov24⟩
        FptGysinBindChart.cov24 7
        ((HodgeComputer.CechDeRham.cechDeRhamComplex FptGysinClass.sU1xTK FptGysinBindChart.cov24).mkH 7
          FptGysinBindChart.bridge6Cocycle FptGysinBindChart.bridge6Cocycle_closed) :=
  FptGysinBindCup.gysinClassM'_cup_omegaR_eq_bridge6Cocycle
