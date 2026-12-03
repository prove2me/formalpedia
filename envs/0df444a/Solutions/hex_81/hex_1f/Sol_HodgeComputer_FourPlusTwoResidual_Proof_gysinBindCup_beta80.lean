-- Prove2me | solution 1 for HodgeComputer.FourPlusTwoResidual.Proof.gysinBindCup_beta80
-- status  : ACCEPTED   (prove)
-- author  : @benediamond
-- created : 2026-12-02T18:59:20.704889+00:00
-- url     : https://prove2.me/submissions/0c6f8e2d-eea8-493f-b39a-be30d796b4ce

import Definitions.hex_14.hex_db.Def_HodgeComputerFPT_GysinBindCup_Cov80
import Theorems.hex_6a.hex_2b.Thm_HodgeComputer_FourPlusTwoResidual_Proof_gysinBindCup_scale
import Theorems.hex_24.hex_6a.Thm_HodgeComputer_FourPlusTwoResidual_Proof_gysinBindCup_cov80_gysin
import Theorems.hex_1e.hex_f2.Thm_HodgeComputer_FourPlusTwoResidual_Proof_gysinBindCup_cov80_omega21
import Theorems.hex_7a.hex_19.Thm_HodgeComputer_FourPlusTwoResidual_Proof_gysinBindCup_cov80_omega30

set_option autoImplicit false

noncomputable section

namespace FptGysinBindCup

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
open FptSymbols FptMonomials FptNormContactSeed FptNormContactMap
open HodgeComputer.CechDeRham FptCech FptGysinClass FptGysinBindAlg FptGysinBindChart
open FptCechOmegaLift hiding wt5 wt5_le_two
open scoped BigOperators

private lemma cov80_opensInter_isLocalization {q : ℕ} (α : Fin (q + 1) → Fin 80) :
    let k0 := idxK (e80.symm (α 0)).2
    ∃ g : Sec sU1xTK (rectOpen k0),
      letI : Algebra (Sec sU1xTK (rectOpen k0)) (Sec sU1xTK (opensInter cov80.open_ α)) :=
        (secRes sU1xTK ((opensInter_le cov80.open_ α 0).trans (open80_le_rectOpen _))).toRingHom.toAlgebra
      IsLocalization.Away g (Sec sU1xTK (opensInter cov80.open_ α)) :=
  HodgeComputer.FourPlusTwoResidual.Proof.gysinBindCup_cov80_gysin.cov80_opensInter_isLocalization α
private lemma gysin80_eq_zero_of_ne {p q : ℕ} (hpq : PLift (p + q = 4))
    (h22 : ¬ (p = 2 ∧ q = 2)) (h31 : ¬ (p = 3 ∧ q = 1)) (α : Fin (q + 1) → Fin 80) :
    gysin80 p q hpq α = 0 :=
  HodgeComputer.FourPlusTwoResidual.Proof.gysinBindCup_cov80_gysin.gysin80_eq_zero_of_ne hpq h22 h31 α
private lemma omega80_eq_zero_of_ne {p q : ℕ} (hpq : PLift (p + q = 3))
    (h30 : ¬ (p = 3 ∧ q = 0)) (h21 : ¬ (p = 2 ∧ q = 1)) (α : Fin (q + 1) → Fin 80) :
    omega80 p q hpq α = 0 :=
  HodgeComputer.FourPlusTwoResidual.Proof.gysinBindCup_cov80_gysin.omega80_eq_zero_of_ne hpq h30 h21 α
private lemma gysin80_22_eq (α : Fin 3 → Fin 80) :
    let k0 := idxK (e80.symm (α 0)).2
    let hk0 : opensInter cov80.open_ α ≤ rectOpen k0 :=
      (opensInter_le cov80.open_ α 0).trans (open80_le_rectOpen _)
    gysin80 2 2 ⟨rfl⟩ α =
      gysinA (K := K) (secRes sU1xTK hk0 ∘ fRect k0)
        (e80.symm (α 0)).1 (e80.symm (α 1)).1 (e80.symm (α 2)).1 :=
  HodgeComputer.FourPlusTwoResidual.Proof.gysinBindCup_cov80_gysin.gysin80_22_eq α
private lemma gysin80_31_eq (α : Fin 2 → Fin 80) :
    let k0 := idxK (e80.symm (α 0)).2
    let hk0 : opensInter cov80.open_ α ≤ rectOpen k0 :=
      (opensInter_le cov80.open_ α 0).trans (open80_le_rectOpen _)
    gysin80 3 1 ⟨rfl⟩ α =
      gysinB (K := K) (secRes sU1xTK hk0 ∘ fRect k0)
        (e80.symm (α 0)).1 (e80.symm (α 1)).1 :=
  HodgeComputer.FourPlusTwoResidual.Proof.gysinBindCup_cov80_gysin.gysin80_31_eq α
private lemma omega80_21_res_val {W : U1_x_TK.Opens} {k0 : Fin 4} (hk0 : W ≤ rectOpen k0)
    (β : Fin 2 → Fin 80) (hWβ : W ≤ opensInter cov80.open_ β) :
    let a0 := idxI (e80.symm (β 0)).2
    let a1 := idxI (e80.symm (β 1)).2
    let u0 := isUnit_GRect_on_cov80 hk0 (hWβ.trans ((opensInter_le cov80.open_ β 0).trans (open80_le_preimage_cov16 _)))
    let u1 := isUnit_GRect_on_cov80 hk0 (hWβ.trans ((opensInter_le cov80.open_ β 1).trans (open80_le_preimage_cov16 _)))
    (deRhamSecRes sU1xTK hWβ 2 (omega80 2 1 ⟨rfl⟩ β)).1 =
      (-(secRes sU1xTK hk0 (RRect k0) * u0.unit⁻¹.1 * u1.unit⁻¹.1)) •
        thetaFormVal (secRes sU1xTK hk0 ∘ v5Rect k0)
          (fun s => KaehlerDifferential.D K (Sec sU1xTK W) (secRes sU1xTK hk0 (z5Rect k0 s))) a0 a1 :=
  HodgeComputer.FourPlusTwoResidual.Proof.gysinBindCup_cov80_omega21.omega80_21_res_val hk0 β hWβ
private lemma omega80_30_res_val {W : U1_x_TK.Opens} {k0 : Fin 4} (hk0 : W ≤ rectOpen k0)
    (β : Fin 1 → Fin 80) (hWβ : W ≤ opensInter cov80.open_ β) :
    ∃ c : Sec sU1xTK W,
      (deRhamSecRes sU1xTK hWβ 3 (omega80 3 0 ⟨rfl⟩ β)).1 =
        c • phiFormVal (secRes sU1xTK hk0 ∘ v5Rect k0)
          (fun s => KaehlerDifferential.D K (Sec sU1xTK W) (secRes sU1xTK hk0 (z5Rect k0 s)))
          (idxI (e80.symm (β 0)).2) :=
  HodgeComputer.FourPlusTwoResidual.Proof.gysinBindCup_cov80_omega30.omega80_30_res_val hk0 β hWβ

private lemma wt5_le_two (s : Fin 5) : wt5 s ≤ 2 := by fin_cases s <;> decide
private lemma isUnit_scale_inv_cup {A : Type*} [CommRing A] {a : A} (ua : IsUnit a)
    (u : Aˣ) (m : ℕ) (u' : IsUnit (u.1 ^ m * a)) :
    u'.unit⁻¹.1 = (u⁻¹.1) ^ m * ua.unit⁻¹.1 := by
  have hL : (u⁻¹.1) ^ m * u.1 ^ m = 1 := by rw [← mul_pow, u.inv_mul, one_pow]
  have hmul : ((u⁻¹.1) ^ m * ua.unit⁻¹.1) * (u.1 ^ m * a) = 1 := by
    calc ((u⁻¹.1) ^ m * ua.unit⁻¹.1) * (u.1 ^ m * a)
        = ((u⁻¹.1) ^ m * u.1 ^ m) * (ua.unit⁻¹.1 * a) := by ring
      _ = 1 * 1 := by rw [hL, ua.val_inv_mul]
      _ = 1 := one_mul 1
  exact u'.mul_right_cancel (u'.val_inv_mul.trans hmul.symm)
private lemma cGysinA_scale {L A : Type*} [Field L] [CommRing A] [Algebra L A]
    (u : Aˣ) (f ft : Fin 6 → A) (fz : Fin 6 → Fin 5 → A) (i j k s : Fin 5) :
    cGysinA (K := L) (fun m => u.1 ^ gysinWt m * f m) (fun m => u.1 ^ gysinWt m * ft m)
        (fun m r => u.1 ^ (gysinWt m - wt5 r) * fz m r) i j k s =
      (u⁻¹.1) ^ wt5 s * cGysinA (K := L) f ft fz i j k s :=
  HodgeComputer.FourPlusTwoResidual.Proof.gysinBindCup_scale.cGysinA_scale u f ft fz i j k s
private lemma fzRect_trans {k ℓ : Fin 4} {W : U1_x_TK.Opens} {hk : W ≤ rectOpen k} {hℓ : W ≤ rectOpen ℓ}
    (T : RectTransData k ℓ hk hℓ) (m : Fin 6) (s : Fin 5) :
    secRes sU1xTK hℓ (fzRect ℓ m s) =
      T.L.1 ^ (gysinWt m - wt5 s) * secRes sU1xTK hk (fzRect k m s) :=
  HodgeComputer.FourPlusTwoResidual.Proof.gysinBindCup_scale.{0, 0}.fzRect_trans T m s

private def castFormCup {L A : Type} [CommRing L] [CommRing A] [Algebra L A] {p₁ p₂ : ℕ} (h : p₁ = p₂) :
    deRhamModule L A p₁ →ₗ[L] deRhamModule L A p₂ :=
  h ▸ LinearMap.id

private lemma castFormCup_coe {L A : Type} [CommRing L] [CommRing A] [Algebra L A] {p₁ p₂ : ℕ} (h : p₁ = p₂)
    (ω : deRhamModule L A p₁) : (castFormCup h ω).1 = ω.1 := by
  subst h; rfl

private lemma opensInter_finCongr_cup {X : Scheme.{0}} {m q₁ q₂ : ℕ} (V : Fin m → X.Opens)
    (α : Fin (q₂ + 1) → Fin m) (h : q₁ + 1 = q₂ + 1) :
    opensInter V α = opensInter V (α ∘ finCongr h) := by
  apply Opens.ext; ext z
  change z ∈ opensInter V α ↔ z ∈ opensInter V (α ∘ finCongr h)
  simp only [mem_opensInter, Function.comp_apply]
  exact ⟨fun hz k => hz _, fun hz k => by
    have := hz ((finCongr h).symm k)
    simpa [Function.comp_apply] using this⟩

/-- Polymorphic cup-piece helper matching `cechCupPiece` definitionally without unfolding `cov80` or `K`. -/
private def cupPieceGen {L : Type} [CommRing L] {X : Scheme.{0}}
    (sX : X ⟶ Spec (CommRingCat.of L)) (U : FinAffineCover X)
    {p₁ q₁ p₂ q₂ p q : ℕ} (hp : p₁ + p₂ = p) (hq : q₁ + q₂ = q)
    (x : (cechDeRhamBicomplex sX U).obj p₁ q₁) (y : (cechDeRhamBicomplex sX U).obj p₂ q₂)
    (α : Fin (q + 1) → Fin U.m) : deRhamSec sX (U.inter α) p :=
  let γ : Fin (q₁ + q₂ + 1) → Fin U.m := α ∘ finCongr (by omega)
  (-1 : ℤ) ^ (q₁ * p₂) •
    castFormCup hp
      (deRhamSecRes sX (le_of_eq (opensInter_finCongr_cup U.open_ α (by omega))) (p₁ + p₂)
        (deRhamWedge L (Sec sX (U.inter γ)) p₁ p₂
          (deRhamSecRes sX (opensInter_le_awFront (q₁ := q₁) (q₂ := q₂) U.open_ γ) p₁
            (x (γ ∘ awFront q₁ q₂)))
          (deRhamSecRes sX (opensInter_le_awBack (q₁ := q₁) (q₂ := q₂) U.open_ γ) p₂
            (y (γ ∘ awBack q₁ q₂)))))

private lemma cechCupGen_apply {L : Type} [CommRing L] {X : Scheme.{0}}
    (sX : X ⟶ Spec (CommRingCat.of L)) (U : FinAffineCover X)
    (x : (cechDeRhamBicomplex sX U).totObj 4)
    (y : (cechDeRhamBicomplex sX U).totObj 3)
    (p q : ℕ) (h : PLift (p + q = 4 + 3)) (α : Fin (q + 1) → Fin U.m) :
    cechCup sX U 4 3 x y p q h α =
      ∑ p₁ : Fin (p + 1),
        if hq₁ : p₁.1 ≤ 4 ∧ 4 - p₁.1 ≤ q then
          cupPieceGen sX U (p₁ := p₁.1) (q₁ := 4 - p₁.1) (p₂ := p - p₁.1) (q₂ := q - (4 - p₁.1))
            (by omega) (by omega)
            (x p₁.1 (4 - p₁.1) ⟨by omega⟩)
            (y (p - p₁.1) (q - (4 - p₁.1)) ⟨by have := h.down; omega⟩) α
        else 0 := rfl

private lemma cupPieceGen_zero_left {L : Type} [CommRing L] {X : Scheme.{0}}
    (sX : X ⟶ Spec (CommRingCat.of L)) (U : FinAffineCover X)
    {p₁ q₁ p₂ q₂ p q : ℕ} (hp : p₁ + p₂ = p) (hq : q₁ + q₂ = q)
    (x : (cechDeRhamBicomplex sX U).obj p₁ q₁) (y : (cechDeRhamBicomplex sX U).obj p₂ q₂)
    (α : Fin (q + 1) → Fin U.m) (hx : ∀ β, x β = 0) :
    cupPieceGen sX U hp hq x y α = 0 := by
  let γ : Fin (q₁ + q₂ + 1) → Fin U.m := α ∘ finCongr (by omega)
  change (-1 : ℤ) ^ (q₁ * p₂) •
    castFormCup hp
      (deRhamSecRes sX (le_of_eq (opensInter_finCongr_cup U.open_ α (by omega))) (p₁ + p₂)
        (deRhamWedge L (Sec sX (U.inter γ)) p₁ p₂
          (deRhamSecRes sX (opensInter_le_awFront (q₁ := q₁) (q₂ := q₂) U.open_ γ) p₁
            (x (γ ∘ awFront q₁ q₂)))
          (deRhamSecRes sX (opensInter_le_awBack (q₁ := q₁) (q₂ := q₂) U.open_ γ) p₂
            (y (γ ∘ awBack q₁ q₂))))) = 0
  rw [hx (γ ∘ awFront q₁ q₂), map_zero, map_zero, LinearMap.zero_apply, map_zero, map_zero, zsmul_zero]

private lemma cupPieceGen_zero_right {L : Type} [CommRing L] {X : Scheme.{0}}
    (sX : X ⟶ Spec (CommRingCat.of L)) (U : FinAffineCover X)
    {p₁ q₁ p₂ q₂ p q : ℕ} (hp : p₁ + p₂ = p) (hq : q₁ + q₂ = q)
    (x : (cechDeRhamBicomplex sX U).obj p₁ q₁) (y : (cechDeRhamBicomplex sX U).obj p₂ q₂)
    (α : Fin (q + 1) → Fin U.m) (hy : ∀ β, y β = 0) :
    cupPieceGen sX U hp hq x y α = 0 := by
  let γ : Fin (q₁ + q₂ + 1) → Fin U.m := α ∘ finCongr (by omega)
  change (-1 : ℤ) ^ (q₁ * p₂) •
    castFormCup hp
      (deRhamSecRes sX (le_of_eq (opensInter_finCongr_cup U.open_ α (by omega))) (p₁ + p₂)
        (deRhamWedge L (Sec sX (U.inter γ)) p₁ p₂
          (deRhamSecRes sX (opensInter_le_awFront (q₁ := q₁) (q₂ := q₂) U.open_ γ) p₁
            (x (γ ∘ awFront q₁ q₂)))
          (deRhamSecRes sX (opensInter_le_awBack (q₁ := q₁) (q₂ := q₂) U.open_ γ) p₂
            (y (γ ∘ awBack q₁ q₂))))) = 0
  rw [hy (γ ∘ awBack q₁ q₂), map_zero, map_zero, map_zero, map_zero, zsmul_zero]

private lemma cupPieceGen_coe_refl {L : Type} [CommRing L] {X : Scheme.{0}}
    (sX : X ⟶ Spec (CommRingCat.of L)) (U : FinAffineCover X)
    {p₁ q₁ p₂ q₂ : ℕ}
    (x : (cechDeRhamBicomplex sX U).obj p₁ q₁) (y : (cechDeRhamBicomplex sX U).obj p₂ q₂)
    (α : Fin (q₁ + q₂ + 1) → Fin U.m) :
    (cupPieceGen sX U (p := p₁ + p₂) (q := q₁ + q₂) rfl rfl x y α).1 =
      (-1 : ℤ) ^ (q₁ * p₂) •
        ((deRhamSecRes sX (opensInter_le_awFront (q₁ := q₁) (q₂ := q₂) U.open_ α) p₁
            (x (α ∘ awFront q₁ q₂))).1 *
         (deRhamSecRes sX (opensInter_le_awBack (q₁ := q₁) (q₂ := q₂) U.open_ α) p₂
            (y (α ∘ awBack q₁ q₂))).1) := by
  unfold cupPieceGen
  rw [AddSubgroupClass.coe_zsmul, castFormCup_coe]
  change (-1 : ℤ) ^ (q₁ * p₂) •
    deRhamAlgMap (secRes sX (le_refl _))
      ((deRhamSecRes sX (opensInter_le_awFront (q₁ := q₁) (q₂ := q₂) U.open_ α) p₁
          (x (α ∘ awFront q₁ q₂))).1 *
       (deRhamSecRes sX (opensInter_le_awBack (q₁ := q₁) (q₂ := q₂) U.open_ α) p₂
          (y (α ∘ awBack q₁ q₂))).1) = _
  rw [secRes_id, deRhamAlgMap_id, AlgHom.id_apply]

private lemma cechCupGen_43_eq {L : Type} [CommRing L] {X : Scheme.{0}}
    (sX : X ⟶ Spec (CommRingCat.of L)) (U : FinAffineCover X)
    (x : (cechDeRhamBicomplex sX U).totObj 4)
    (y : (cechDeRhamBicomplex sX U).totObj 3) (α : Fin 4 → Fin U.m)
    (hx1 : ∀ β, x 1 3 ⟨rfl⟩ β = 0) (hy1 : ∀ β, y 1 2 ⟨rfl⟩ β = 0) (hx4 : ∀ β, x 4 0 ⟨rfl⟩ β = 0) :
    cechCup sX U 4 3 x y 4 3 ⟨rfl⟩ α =
      cupPieceGen sX U (p₁ := 2) (q₁ := 2) (p₂ := 2) (q₂ := 1) rfl rfl (x 2 2 ⟨rfl⟩) (y 2 1 ⟨rfl⟩) α := by
  rw [cechCupGen_apply, Fin.sum_univ_five]
  have h1 : cupPieceGen sX U (p₁ := 1) (q₁ := 3) (p₂ := 3) (q₂ := 0) (p := 4) (q := 3) rfl rfl
      (x 1 3 ⟨rfl⟩) (y 3 0 ⟨rfl⟩) α = 0 :=
    cupPieceGen_zero_left sX U (p₁ := 1) (q₁ := 3) (p₂ := 3) (q₂ := 0) (p := 4) (q := 3) rfl rfl
      (x 1 3 ⟨rfl⟩) (y 3 0 ⟨rfl⟩) α hx1
  have h3 : cupPieceGen sX U (p₁ := 3) (q₁ := 1) (p₂ := 1) (q₂ := 2) (p := 4) (q := 3) rfl rfl
      (x 3 1 ⟨rfl⟩) (y 1 2 ⟨rfl⟩) α = 0 :=
    cupPieceGen_zero_right sX U (p₁ := 3) (q₁ := 1) (p₂ := 1) (q₂ := 2) (p := 4) (q := 3) rfl rfl
      (x 3 1 ⟨rfl⟩) (y 1 2 ⟨rfl⟩) α hy1
  have h4 : cupPieceGen sX U (p₁ := 4) (q₁ := 0) (p₂ := 0) (q₂ := 3) (p := 4) (q := 3) rfl rfl
      (x 4 0 ⟨rfl⟩) (y 0 3 ⟨rfl⟩) α = 0 :=
    cupPieceGen_zero_left sX U (p₁ := 4) (q₁ := 0) (p₂ := 0) (q₂ := 3) (p := 4) (q := 3) rfl rfl
      (x 4 0 ⟨rfl⟩) (y 0 3 ⟨rfl⟩) α hx4
  have h0 : ¬ ((0 : Fin 5).1 ≤ 4 ∧ 4 - (0 : Fin 5).1 ≤ 3) := by decide
  rw [dif_neg h0, dif_pos (by decide), dif_pos (by decide),
    dif_pos (by decide), dif_pos (by decide)]
  change 0 + cupPieceGen sX U (p₁ := 1) (q₁ := 3) (p₂ := 3) (q₂ := 0) rfl rfl (x 1 3 ⟨rfl⟩) (y 3 0 ⟨rfl⟩) α +
      cupPieceGen sX U (p₁ := 2) (q₁ := 2) (p₂ := 2) (q₂ := 1) rfl rfl (x 2 2 ⟨rfl⟩) (y 2 1 ⟨rfl⟩) α +
      cupPieceGen sX U (p₁ := 3) (q₁ := 1) (p₂ := 1) (q₂ := 2) rfl rfl (x 3 1 ⟨rfl⟩) (y 1 2 ⟨rfl⟩) α +
      cupPieceGen sX U (p₁ := 4) (q₁ := 0) (p₂ := 0) (q₂ := 3) rfl rfl (x 4 0 ⟨rfl⟩) (y 0 3 ⟨rfl⟩) α = _
  rw [h1, h3, h4]
  abel

private lemma cechCupGen_52_eq {L : Type} [CommRing L] {X : Scheme.{0}}
    (sX : X ⟶ Spec (CommRingCat.of L)) (U : FinAffineCover X)
    (x : (cechDeRhamBicomplex sX U).totObj 4)
    (y : (cechDeRhamBicomplex sX U).totObj 3) (α : Fin 3 → Fin U.m)
    (hx4 : ∀ β, x 4 0 ⟨rfl⟩ β = 0) :
    cechCup sX U 4 3 x y 5 2 ⟨rfl⟩ α =
      cupPieceGen sX U (p₁ := 2) (q₁ := 2) (p₂ := 3) (q₂ := 0) rfl rfl (x 2 2 ⟨rfl⟩) (y 3 0 ⟨rfl⟩) α +
      cupPieceGen sX U (p₁ := 3) (q₁ := 1) (p₂ := 2) (q₂ := 1) rfl rfl (x 3 1 ⟨rfl⟩) (y 2 1 ⟨rfl⟩) α := by
  rw [cechCupGen_apply, Fin.sum_univ_six]
  have h4 : cupPieceGen sX U (p₁ := 4) (q₁ := 0) (p₂ := 1) (q₂ := 2) (p := 5) (q := 2) rfl rfl
      (x 4 0 ⟨rfl⟩) (y 1 2 ⟨rfl⟩) α = 0 :=
    cupPieceGen_zero_left sX U (p₁ := 4) (q₁ := 0) (p₂ := 1) (q₂ := 2) (p := 5) (q := 2) rfl rfl
      (x 4 0 ⟨rfl⟩) (y 1 2 ⟨rfl⟩) α hx4
  rw [dif_neg (by decide), dif_neg (by decide), dif_pos (by decide),
    dif_pos (by decide), dif_pos (by decide), dif_neg (by decide)]
  change 0 + 0 + cupPieceGen sX U (p₁ := 2) (q₁ := 2) (p₂ := 3) (q₂ := 0) rfl rfl (x 2 2 ⟨rfl⟩) (y 3 0 ⟨rfl⟩) α +
      cupPieceGen sX U (p₁ := 3) (q₁ := 1) (p₂ := 2) (q₂ := 1) rfl rfl (x 3 1 ⟨rfl⟩) (y 2 1 ⟨rfl⟩) α +
      cupPieceGen sX U (p₁ := 4) (q₁ := 0) (p₂ := 1) (q₂ := 2) rfl rfl (x 4 0 ⟨rfl⟩) (y 1 2 ⟨rfl⟩) α + 0 = _
  rw [h4]
  abel

private lemma cechCupGen_61_eq {L : Type} [CommRing L] {X : Scheme.{0}}
    (sX : X ⟶ Spec (CommRingCat.of L)) (U : FinAffineCover X)
    (x : (cechDeRhamBicomplex sX U).totObj 4)
    (y : (cechDeRhamBicomplex sX U).totObj 3) (α : Fin 2 → Fin U.m)
    (hx4 : ∀ β, x 4 0 ⟨rfl⟩ β = 0) :
    cechCup sX U 4 3 x y 6 1 ⟨rfl⟩ α =
      cupPieceGen sX U (p₁ := 3) (q₁ := 1) (p₂ := 3) (q₂ := 0) rfl rfl (x 3 1 ⟨rfl⟩) (y 3 0 ⟨rfl⟩) α := by
  rw [cechCupGen_apply, Fin.sum_univ_seven]
  have h4 : cupPieceGen sX U (p₁ := 4) (q₁ := 0) (p₂ := 2) (q₂ := 1) (p := 6) (q := 1) rfl rfl
      (x 4 0 ⟨rfl⟩) (y 2 1 ⟨rfl⟩) α = 0 :=
    cupPieceGen_zero_left sX U (p₁ := 4) (q₁ := 0) (p₂ := 2) (q₂ := 1) (p := 6) (q := 1) rfl rfl
      (x 4 0 ⟨rfl⟩) (y 2 1 ⟨rfl⟩) α hx4
  rw [dif_neg (by decide), dif_neg (by decide), dif_neg (by decide),
    dif_pos (by decide), dif_pos (by decide), dif_neg (by decide),
    dif_neg (by decide)]
  change 0 + 0 + 0 + cupPieceGen sX U (p₁ := 3) (q₁ := 1) (p₂ := 3) (q₂ := 0) rfl rfl (x 3 1 ⟨rfl⟩) (y 3 0 ⟨rfl⟩) α +
      cupPieceGen sX U (p₁ := 4) (q₁ := 0) (p₂ := 2) (q₂ := 1) rfl rfl (x 4 0 ⟨rfl⟩) (y 2 1 ⟨rfl⟩) α + 0 + 0 = _
  rw [h4]
  abel

lemma beta80Scalar_res (k : Fin 4) {W V : U1_x_TK.Opens} (hVW : V ≤ W) (hk : W ≤ rectOpen k)
    (r0 r1 r2 a : Fin 5)
    (h0 : IsUnit ((secRes sU1xTK hk ∘ fRect k) r0.castSucc))
    (h1 : IsUnit ((secRes sU1xTK hk ∘ fRect k) r1.castSucc))
    (h2 : IsUnit ((secRes sU1xTK hk ∘ fRect k) r2.castSucc))
    (uW : IsUnit (secRes sU1xTK hk (GRect k a)))
    (uV : IsUnit (secRes sU1xTK (hVW.trans hk) (GRect k a))) :
    secRes sU1xTK hVW (beta80Scalar k hk r0 r1 r2 a uW) =
      beta80Scalar k (hVW.trans hk) r0 r1 r2 a uV := by
  dsimp only [beta80Scalar]
  rw [map_mul, map_mul]
  have hcomp : ∀ x : Sec sU1xTK (rectOpen k),
      secRes sU1xTK hVW (secRes sU1xTK hk x) = secRes sU1xTK (hVW.trans hk) x := fun x =>
    AlgHom.congr_fun (secRes_comp sU1xTK hVW hk) x
  have hu : secRes sU1xTK hVW uW.unit⁻¹.1 = uV.unit⁻¹.1 := by
    have h := congrArg (secRes sU1xTK hVW) uW.val_inv_mul
    rw [map_mul, hcomp, map_one] at h
    exact uV.mul_right_cancel (h.trans uV.val_inv_mul.symm)
  rw [hcomp, hu]
  congr 1; congr 1
  rw [cGysinA_map (secRes sU1xTK hVW) _ _ _ r0 r1 r2 h0 h1 h2]
  congr 1
  · funext m; exact hcomp (fRect k m)
  · funext m; exact hcomp (ftRect k m)
  · funext m s; exact hcomp (fzRect k m s)

lemma beta80Scalar_chart_change (k ℓ : Fin 4) {W : U1_x_TK.Opens}
    (hk : W ≤ rectOpen k) (hℓ : W ≤ rectOpen ℓ) (r0 r1 r2 a : Fin 5)
    (uk : IsUnit (secRes sU1xTK hk (GRect k a)))
    (uℓ : IsUnit (secRes sU1xTK hℓ (GRect ℓ a))) :
    beta80Scalar ℓ hℓ r0 r1 r2 a uℓ = beta80Scalar k hk r0 r1 r2 a uk := by
  let T := mkRectTransData k ℓ hk hℓ
  dsimp only [beta80Scalar]
  have hf : (secRes sU1xTK hℓ ∘ fRect ℓ) = fun m => T.L.1 ^ gysinWt m * (secRes sU1xTK hk ∘ fRect k) m :=
    funext T.f_eq
  have hft : (secRes sU1xTK hℓ ∘ ftRect ℓ) = fun m => T.L.1 ^ gysinWt m * (secRes sU1xTK hk ∘ ftRect k) m :=
    funext T.ft_eq
  have hfz : (fun m s => secRes sU1xTK hℓ (fzRect ℓ m s)) =
      fun m s => T.L.1 ^ (gysinWt m - wt5 s) * secRes sU1xTK hk (fzRect k m s) :=
    funext fun m => funext fun s => fzRect_trans T m s
  have huℓ_eq : uℓ.unit⁻¹.1 = (T.L⁻¹.1) ^ (6 - wt5 a) * uk.unit⁻¹.1 := by
    have hG := T.G_eq a
    have u' : IsUnit (T.L.1 ^ (6 - wt5 a) * secRes sU1xTK hk (GRect k a)) := hG ▸ uℓ
    have hinv := isUnit_scale_inv_cup uk T.L (6 - wt5 a) u'
    have hmul : uℓ.unit⁻¹.1 * (T.L.1 ^ (6 - wt5 a) * secRes sU1xTK hk (GRect k a)) = 1 := by
      rw [← hG]; exact uℓ.val_inv_mul
    exact (u'.mul_right_cancel (hmul.trans u'.val_inv_mul.symm)).trans hinv
  rw [hf, hft, hfz, RRect_trans T, cGysinA_scale T.L, huℓ_eq]
  have hwa : wt5 a ≤ 6 := le_trans (wt5_le_two a) (by decide)
  have h6 : T.L.1 ^ 6 * (T.L⁻¹.1) ^ wt5 a * (T.L⁻¹.1) ^ (6 - wt5 a) = 1 := by
    rw [mul_assoc, ← pow_add, Nat.add_sub_of_le hwa, ← mul_pow, T.L.mul_inv, one_pow]
  linear_combination (secRes sU1xTK hk (RRect k) *
    cGysinA (K := K) (secRes sU1xTK hk ∘ fRect k) (secRes sU1xTK hk ∘ ftRect k)
      (fun m s => secRes sU1xTK hk (fzRect k m s)) r0 r1 r2 a * uk.unit⁻¹.1) * h6

lemma beta80_eq_zero_of_ne {p q : ℕ} (hpq : PLift (p + q = 6)) (hne : ¬ (p = 4 ∧ q = 2)) :
    (beta80 p q hpq : cechObj sU1xTK cov80.open_ p q) = 0 := by
  unfold beta80
  exact dite_eq_right_iff.mpr fun h => (hne h).elim

lemma beta80_apply_eq_zero_of_ne {p q : ℕ} (hpq : PLift (p + q = 6))
    (hne : ¬ (p = 4 ∧ q = 2)) (α : Fin (q + 1) → Fin 80) :
    beta80 p q hpq α = 0 :=
  congrFun (beta80_eq_zero_of_ne hpq hne) α

/-- Helper: `omegaTK3Rect` restricted to `W` satisfies `u⁻¹ • phiFormVal = (deRhamSecRes hk 3 (omegaTK3Rect k)).1`. -/
lemma u_inv_smul_phiFormVal_eq_omegaTK3 (k : Fin 4) {W : U1_x_TK.Opens} (hk : W ≤ rectOpen k)
    (r : Fin 5) (u : IsUnit (secRes sU1xTK hk (GRect k r))) :
    u.unit⁻¹.1 • phiFormVal (secRes sU1xTK hk ∘ v5Rect k)
        (fun s => KaehlerDifferential.D K (Sec sU1xTK W) (secRes sU1xTK hk (z5Rect k s))) r =
      (deRhamSecRes sU1xTK hk 3 (omegaTK3Rect k)).1 := by
  have hG := GRect_smul_omegaTK3Rect k r
  have hmap := congrArg (deRhamAlgMap (secRes sU1xTK hk)) hG
  rw [deRhamAlgMap_smul, deRhamAlgMap_phiFormVal] at hmap
  have hDz : (fun s => kaehlerMap (secRes sU1xTK hk) (KaehlerDifferential.D K _ (z5Rect k s))) =
      fun s => KaehlerDifferential.D K (Sec sU1xTK W) (secRes sU1xTK hk (z5Rect k s)) :=
    funext fun s => kaehlerMap_D (secRes sU1xTK hk) (z5Rect k s)
  rw [hDz] at hmap
  have h1 := congrArg (u.unit⁻¹.1 • ·) hmap.symm
  rw [smul_smul, u.val_inv_mul, one_smul] at h1
  exact h1

/-- Helper: cup product `(2, 2) + (2, 1)` on `cov80` equals `dt ∧ R (c_{a₂} g_{a₂} - c_{a₃} g_{a₃}) • Ω_{T_K}`. -/
lemma cechCup80_gysin_omega_43 (α : Fin 4 → Fin 80) :
    let k0 := idxK (e80.symm (α 0)).2
    let hk0 : opensInter cov80.open_ α ≤ rectOpen k0 :=
      (opensInter_le cov80.open_ α 0).trans (open80_le_rectOpen _)
    let ua2 := isUnit_GRect_on_cov80 hk0 ((opensInter_le cov80.open_ α 2).trans (open80_le_preimage_cov16 _))
    let ua3 := isUnit_GRect_on_cov80 hk0 ((opensInter_le cov80.open_ α 3).trans (open80_le_preimage_cov16 _))
    cechCup sU1xTK cov80 4 3 gysin80 omega80 4 3 ⟨rfl⟩ α =
      dtMulOmegaTK4 k0 hk0
        (beta80Scalar k0 hk0 (e80.symm (α 0)).1 (e80.symm (α 1)).1 (e80.symm (α 2)).1
            (idxI (e80.symm (α 2)).2) ua2 -
         beta80Scalar k0 hk0 (e80.symm (α 0)).1 (e80.symm (α 1)).1 (e80.symm (α 2)).1
            (idxI (e80.symm (α 3)).2) ua3) := by
  intro k0 hk0 ua2 ua3
  rw [cechCupGen_43_eq sU1xTK cov80 gysin80 omega80 α
    (gysin80_eq_zero_of_ne ⟨rfl⟩ (by decide) (by decide))
    (omega80_eq_zero_of_ne ⟨rfl⟩ (by decide) (by decide))
    (gysin80_eq_zero_of_ne ⟨rfl⟩ (by decide) (by decide))]
  apply Subtype.ext
  rw [cupPieceGen_coe_refl sU1xTK cov80, show (-1 : ℤ) ^ (2 * 2) = 1 by decide, one_zsmul]
  let W := opensInter cov80.open_ α
  have hL : deRhamSecRes sU1xTK (opensInter_le_awFront (q₁ := 2) (q₂ := 1) cov80.open_ α) 2
      (gysin80 2 2 ⟨rfl⟩ (α ∘ awFront 2 1)) =
      gysinA (K := K) (secRes sU1xTK hk0 ∘ fRect k0)
        (e80.symm (α 0)).1 (e80.symm (α 1)).1 (e80.symm (α 2)).1 := by
    rw [gysin80_22_eq (α ∘ awFront 2 1)]
    dsimp only [Function.comp_apply, awFront, Fin.castLE_mk]
    have hu : ∀ m : Fin 3, IsUnit ((secRes sU1xTK
        ((opensInter_le cov80.open_ (α ∘ awFront 2 1) 0).trans (open80_le_rectOpen _)) ∘ fRect k0)
        (e80.symm (α (awFront 2 1 m))).1.castSucc) := fun m => by
      have hle := (opensInter_le cov80.open_ (α ∘ awFront 2 1) m).trans (open80_le_open20 _)
      have h1 := isUnit_cov6Gen_on_inter ((opensInter_le cov80.open_ (α ∘ awFront 2 1) 0).trans (open80_le_rectOpen _))
        (by rw [open24_castSucc_eq_open20]; exact hle)
      have hg : cov6Gen (fRect k0) (q5Rect k0) (e80.symm (α (awFront 2 1 m))).1.castSucc =
          fRect k0 (e80.symm (α (awFront 2 1 m))).1.castSucc := by
        generalize (e80.symm (α (awFront 2 1 m))).1 = r; fin_cases r <;> rfl
      change IsUnit (secRes sU1xTK _ (fRect k0 (e80.symm (α (awFront 2 1 m))).1.castSucc))
      rw [← hg]; exact h1
    change deRhamMap (secRes sU1xTK _) 2
        (gysinA (K := K) (secRes sU1xTK ((opensInter_le cov80.open_ (α ∘ awFront 2 1) 0).trans (open80_le_rectOpen _)) ∘ fRect k0)
          (e80.symm (α (awFront 2 1 0))).1 (e80.symm (α (awFront 2 1 1))).1 (e80.symm (α (awFront 2 1 2))).1) = _
    rw [gysinA_map (secRes sU1xTK _) _ (hu 0) (hu 1) (hu 2)]
    have hcf : (secRes sU1xTK (opensInter_le_awFront (q₁ := 2) (q₂ := 1) cov80.open_ α) ∘
        (secRes sU1xTK ((opensInter_le cov80.open_ (α ∘ awFront 2 1) 0).trans (open80_le_rectOpen _)) ∘ fRect k0)) =
        (secRes sU1xTK hk0 ∘ fRect k0) :=
      funext fun m => AlgHom.congr_fun (secRes_comp sU1xTK _ _) (fRect k0 m)
    rw [hcf]; rfl
  have hR := omega80_21_res_val hk0 (α ∘ awBack 2 1)
    (opensInter_le_awBack (q₁ := 2) (q₂ := 1) cov80.open_ α)
  have hvG : ∑ m : Fin 5, (secRes sU1xTK hk0 ∘ v5Rect k0) m * (secRes sU1xTK hk0 ∘ GRect k0) m = 0 := by
    simp only [Function.comp_apply, ← map_mul, ← map_sum, euler_GRect, map_zero]
  have hGdz : ∑ s : Fin 5, (secRes sU1xTK hk0 ∘ GRect k0) s •
      KaehlerDifferential.D K (Sec sU1xTK W) (secRes sU1xTK hk0 (z5Rect k0 s)) = 0 := by
    have h := congrArg (kaehlerMap (secRes sU1xTK hk0)) (sum_GRect_D_z5Rect k0)
    rw [map_sum, map_zero] at h
    simpa only [Function.comp_apply, kaehlerMap_smul, kaehlerMap_D] using h
  have hDf : ∀ m : Fin 6, KaehlerDifferential.D K (Sec sU1xTK W) (secRes sU1xTK hk0 (fRect k0 m)) =
      secRes sU1xTK hk0 (ftRect k0 m) • KaehlerDifferential.D K (Sec sU1xTK W) (secRes sU1xTK hk0 (tRect k0)) +
      ∑ s : Fin 5, secRes sU1xTK hk0 (fzRect k0 m s) •
        KaehlerDifferential.D K (Sec sU1xTK W) (secRes sU1xTK hk0 (z5Rect k0 s)) := fun m => by
    have h := congrArg (kaehlerMap (secRes sU1xTK hk0)) (D_fRect k0 m)
    rw [kaehlerMap_D, map_add, kaehlerMap_smul, kaehlerMap_D, map_sum] at h
    simpa only [kaehlerMap_smul, kaehlerMap_D] using h
  have heul : ∀ m : Fin 6, ∑ s : Fin 5, (secRes sU1xTK hk0 ∘ v5Rect k0) s *
      secRes sU1xTK hk0 (fzRect k0 m s) = (gysinWt m : Sec sU1xTK W) * secRes sU1xTK hk0 (fRect k0 m) := fun m => by
    have h := congrArg (secRes sU1xTK hk0) (euler_fzRect k0 m)
    rw [map_sum, map_mul, map_natCast] at h
    simpa only [Function.comp_apply, map_mul] using h
  have hwedge := gysinA_mul_omegaFormVal (K := K) hvG hGdz
    (secRes sU1xTK hk0 ∘ fRect k0) (secRes sU1xTK hk0 ∘ ftRect k0) (fun m s => secRes sU1xTK hk0 (fzRect k0 m s))
    hDf heul (e80.symm (α 0)).1 (e80.symm (α 1)).1 (e80.symm (α 2)).1
    (idxI (e80.symm (α 2)).2) (idxI (e80.symm (α 3)).2) (idxI (e80.symm (α 2)).2)
    (secRes sU1xTK hk0 (RRect k0)) ua2.unit⁻¹.1 ua3.unit⁻¹.1 ua2.unit⁻¹.1
    ua2.val_inv_mul ua3.val_inv_mul ua2.val_inv_mul
  rw [hL, hR]
  have hphi_om := u_inv_smul_phiFormVal_eq_omegaTK3 k0 hk0 (idxI (e80.symm (α 2)).2) ua2
  refine hwedge.trans ?_
  rw [hphi_om]
  rfl

/-- Helper: `(5, 2)` cup product on `cov80` vanishes (`gysinA ∧ τ = 0` and `gysinB ∧ ω = 0`). -/
lemma cechCup80_gysin_omega_52 (α : Fin 3 → Fin 80) :
    cechCup sU1xTK cov80 4 3 gysin80 omega80 5 2 ⟨rfl⟩ α = 0 := by
  rw [cechCupGen_52_eq sU1xTK cov80 gysin80 omega80 α (gysin80_eq_zero_of_ne ⟨rfl⟩ (by decide) (by decide))]
  let k0 := idxK (e80.symm (α 0)).2
  let W := opensInter cov80.open_ α
  have hk0 : W ≤ rectOpen k0 := (opensInter_le cov80.open_ α 0).trans (open80_le_rectOpen _)
  have ua0 := isUnit_GRect_on_cov80 hk0 ((opensInter_le cov80.open_ α 0).trans (open80_le_preimage_cov16 _))
  have hvG : ∑ m : Fin 5, (secRes sU1xTK hk0 ∘ v5Rect k0) m * (secRes sU1xTK hk0 ∘ GRect k0) m = 0 := by
    simp only [Function.comp_apply, ← map_mul, ← map_sum, euler_GRect, map_zero]
  have hGdz : ∑ s : Fin 5, (secRes sU1xTK hk0 ∘ GRect k0) s •
      KaehlerDifferential.D K (Sec sU1xTK W) (secRes sU1xTK hk0 (z5Rect k0 s)) = 0 := by
    have h := congrArg (kaehlerMap (secRes sU1xTK hk0)) (sum_GRect_D_z5Rect k0)
    rw [map_sum, map_zero] at h
    simpa only [Function.comp_apply, kaehlerMap_smul, kaehlerMap_D] using h
  have hDf : ∀ m : Fin 6, KaehlerDifferential.D K (Sec sU1xTK W) (secRes sU1xTK hk0 (fRect k0 m)) =
      secRes sU1xTK hk0 (ftRect k0 m) • KaehlerDifferential.D K (Sec sU1xTK W) (secRes sU1xTK hk0 (tRect k0)) +
      ∑ s : Fin 5, secRes sU1xTK hk0 (fzRect k0 m s) •
        KaehlerDifferential.D K (Sec sU1xTK W) (secRes sU1xTK hk0 (z5Rect k0 s)) := fun m => by
    have h := congrArg (kaehlerMap (secRes sU1xTK hk0)) (D_fRect k0 m)
    rw [kaehlerMap_D, map_add, kaehlerMap_smul, kaehlerMap_D, map_sum] at h
    simpa only [kaehlerMap_smul, kaehlerMap_D] using h
  have heul : ∀ m : Fin 6, ∑ s : Fin 5, (secRes sU1xTK hk0 ∘ v5Rect k0) s *
      secRes sU1xTK hk0 (fzRect k0 m s) = (gysinWt m : Sec sU1xTK W) * secRes sU1xTK hk0 (fRect k0 m) := fun m => by
    have h := congrArg (secRes sU1xTK hk0) (euler_fzRect k0 m)
    rw [map_sum, map_mul, map_natCast] at h
    simpa only [Function.comp_apply, map_mul] using h
  have h2 : cupPieceGen sU1xTK cov80 (p₁ := 2) (q₁ := 2) (p₂ := 3) (q₂ := 0) (p := 5) (q := 2) rfl rfl
      (gysin80 2 2 ⟨rfl⟩) (omega80 3 0 ⟨rfl⟩) α = 0 := by
    apply Subtype.ext
    rw [cupPieceGen_coe_refl sU1xTK cov80]
    have hL : deRhamSecRes sU1xTK (opensInter_le_awFront (q₁ := 2) (q₂ := 0) cov80.open_ α) 2
        (gysin80 2 2 ⟨rfl⟩ (α ∘ awFront 2 0)) =
        gysinA (K := K) (secRes sU1xTK hk0 ∘ fRect k0)
          (e80.symm (α 0)).1 (e80.symm (α 1)).1 (e80.symm (α 2)).1 := by
      rw [gysin80_22_eq (α ∘ awFront 2 0)]
      dsimp only [Function.comp_apply]
      have hu : ∀ m : Fin 3, IsUnit ((secRes sU1xTK
          ((opensInter_le cov80.open_ (α ∘ awFront 2 0) 0).trans (open80_le_rectOpen _)) ∘ fRect k0)
          (e80.symm (α (awFront 2 0 m))).1.castSucc) := fun m => by
        have hle := (opensInter_le cov80.open_ (α ∘ awFront 2 0) m).trans (open80_le_open20 _)
        have h1 := isUnit_cov6Gen_on_inter ((opensInter_le cov80.open_ (α ∘ awFront 2 0) 0).trans (open80_le_rectOpen _))
          (by rw [open24_castSucc_eq_open20]; exact hle)
        have hg : cov6Gen (fRect k0) (q5Rect k0) (e80.symm (α (awFront 2 0 m))).1.castSucc =
            fRect k0 (e80.symm (α (awFront 2 0 m))).1.castSucc := by
          generalize (e80.symm (α (awFront 2 0 m))).1 = r; fin_cases r <;> rfl
        change IsUnit (secRes sU1xTK _ (fRect k0 (e80.symm (α (awFront 2 0 m))).1.castSucc))
        rw [← hg]; exact h1
      change deRhamMap (secRes sU1xTK _) 2
          (gysinA (K := K) (secRes sU1xTK ((opensInter_le cov80.open_ (α ∘ awFront 2 0) 0).trans (open80_le_rectOpen _)) ∘ fRect k0)
            (e80.symm (α (awFront 2 0 0))).1 (e80.symm (α (awFront 2 0 1))).1 (e80.symm (α (awFront 2 0 2))).1) = _
      rw [gysinA_map (secRes sU1xTK _) _ (hu 0) (hu 1) (hu 2)]
      have hcf : (secRes sU1xTK (opensInter_le_awFront (q₁ := 2) (q₂ := 0) cov80.open_ α) ∘
          (secRes sU1xTK ((opensInter_le cov80.open_ (α ∘ awFront 2 0) 0).trans (open80_le_rectOpen _)) ∘ fRect k0)) =
          (secRes sU1xTK hk0 ∘ fRect k0) :=
        funext fun m => AlgHom.congr_fun (secRes_comp sU1xTK _ _) (fRect k0 m)
      rw [hcf]; rfl
    obtain ⟨c, hc⟩ := omega80_30_res_val hk0 (α ∘ awBack 2 0)
      (opensInter_le_awBack (q₁ := 2) (q₂ := 0) cov80.open_ α)
    rw [hL, hc, Algebra.mul_smul_comm,
      gysinA_mul_phiFormVal_eq_zero hvG hGdz (idxI (e80.symm (α 0)).2) ua0.unit⁻¹.1 ua0.val_inv_mul
        (secRes sU1xTK hk0 ∘ fRect k0) (secRes sU1xTK hk0 ∘ ftRect k0)
        (fun m s => secRes sU1xTK hk0 (fzRect k0 m s)) hDf heul
        (e80.symm (α 0)).1 (e80.symm (α 1)).1 (e80.symm (α 2)).1 _,
      smul_zero, zsmul_zero]; rfl
  have h3 : cupPieceGen sU1xTK cov80 (p₁ := 3) (q₁ := 1) (p₂ := 2) (q₂ := 1) (p := 5) (q := 2) rfl rfl
      (gysin80 3 1 ⟨rfl⟩) (omega80 2 1 ⟨rfl⟩) α = 0 := by
    apply Subtype.ext
    rw [cupPieceGen_coe_refl sU1xTK cov80]
    have hL : deRhamSecRes sU1xTK (opensInter_le_awFront (q₁ := 1) (q₂ := 1) cov80.open_ α) 3
        (gysin80 3 1 ⟨rfl⟩ (α ∘ awFront 1 1)) =
        gysinB (K := K) (secRes sU1xTK hk0 ∘ fRect k0)
          (e80.symm (α 0)).1 (e80.symm (α 1)).1 := by
      rw [gysin80_31_eq (α ∘ awFront 1 1)]
      dsimp only [Function.comp_apply]
      have hu : ∀ m : Fin 2, IsUnit ((secRes sU1xTK
          ((opensInter_le cov80.open_ (α ∘ awFront 1 1) 0).trans (open80_le_rectOpen _)) ∘ fRect k0)
          (e80.symm (α (awFront 1 1 m))).1.castSucc) := fun m => by
        have hle := (opensInter_le cov80.open_ (α ∘ awFront 1 1) m).trans (open80_le_open20 _)
        have h1 := isUnit_cov6Gen_on_inter ((opensInter_le cov80.open_ (α ∘ awFront 1 1) 0).trans (open80_le_rectOpen _))
          (by rw [open24_castSucc_eq_open20]; exact hle)
        have hg : cov6Gen (fRect k0) (q5Rect k0) (e80.symm (α (awFront 1 1 m))).1.castSucc =
            fRect k0 (e80.symm (α (awFront 1 1 m))).1.castSucc := by
          generalize (e80.symm (α (awFront 1 1 m))).1 = r; fin_cases r <;> rfl
        change IsUnit (secRes sU1xTK _ (fRect k0 (e80.symm (α (awFront 1 1 m))).1.castSucc))
        rw [← hg]; exact h1
      change deRhamMap (secRes sU1xTK _) 3
          (gysinB (K := K) (secRes sU1xTK ((opensInter_le cov80.open_ (α ∘ awFront 1 1) 0).trans (open80_le_rectOpen _)) ∘ fRect k0)
            (e80.symm (α (awFront 1 1 0))).1 (e80.symm (α (awFront 1 1 1))).1) = _
      rw [gysinB_map (secRes sU1xTK _) _ (hu 0) (hu 1)]
      have hcf : (secRes sU1xTK (opensInter_le_awFront (q₁ := 1) (q₂ := 1) cov80.open_ α) ∘
          (secRes sU1xTK ((opensInter_le cov80.open_ (α ∘ awFront 1 1) 0).trans (open80_le_rectOpen _)) ∘ fRect k0)) =
          (secRes sU1xTK hk0 ∘ fRect k0) :=
        funext fun m => AlgHom.congr_fun (secRes_comp sU1xTK _ _) (fRect k0 m)
      rw [hcf]; rfl
    have hR := omega80_21_res_val hk0 (α ∘ awBack 1 1)
      (opensInter_le_awBack (q₁ := 1) (q₂ := 1) cov80.open_ α)
    rw [hL, hR, Algebra.mul_smul_comm,
      gysinB_mul_thetaFormVal_eq_zero hvG hGdz (idxI (e80.symm (α 0)).2) ua0.unit⁻¹.1 ua0.val_inv_mul
        (secRes sU1xTK hk0 ∘ fRect k0) (secRes sU1xTK hk0 ∘ ftRect k0)
        (fun m s => secRes sU1xTK hk0 (fzRect k0 m s)) hDf heul
        (e80.symm (α 0)).1 (e80.symm (α 1)).1 _ _,
      smul_zero, zsmul_zero]; rfl
  rw [h2, h3, add_zero]

/-- Helper: `(6, 1)` cup product on `cov80` vanishes (`gysinB ∧ τ = 0`). -/
lemma cechCup80_gysin_omega_61 (α : Fin 2 → Fin 80) :
    cechCup sU1xTK cov80 4 3 gysin80 omega80 6 1 ⟨rfl⟩ α = 0 := by
  rw [cechCupGen_61_eq sU1xTK cov80 gysin80 omega80 α (gysin80_eq_zero_of_ne ⟨rfl⟩ (by decide) (by decide))]
  let k0 := idxK (e80.symm (α 0)).2
  let W := opensInter cov80.open_ α
  have hk0 : W ≤ rectOpen k0 := (opensInter_le cov80.open_ α 0).trans (open80_le_rectOpen _)
  have ua0 := isUnit_GRect_on_cov80 hk0 ((opensInter_le cov80.open_ α 0).trans (open80_le_preimage_cov16 _))
  have hvG : ∑ m : Fin 5, (secRes sU1xTK hk0 ∘ v5Rect k0) m * (secRes sU1xTK hk0 ∘ GRect k0) m = 0 := by
    simp only [Function.comp_apply, ← map_mul, ← map_sum, euler_GRect, map_zero]
  have hGdz : ∑ s : Fin 5, (secRes sU1xTK hk0 ∘ GRect k0) s •
      KaehlerDifferential.D K (Sec sU1xTK W) (secRes sU1xTK hk0 (z5Rect k0 s)) = 0 := by
    have h := congrArg (kaehlerMap (secRes sU1xTK hk0)) (sum_GRect_D_z5Rect k0)
    rw [map_sum, map_zero] at h
    simpa only [Function.comp_apply, kaehlerMap_smul, kaehlerMap_D] using h
  have hDf : ∀ m : Fin 6, KaehlerDifferential.D K (Sec sU1xTK W) (secRes sU1xTK hk0 (fRect k0 m)) =
      secRes sU1xTK hk0 (ftRect k0 m) • KaehlerDifferential.D K (Sec sU1xTK W) (secRes sU1xTK hk0 (tRect k0)) +
      ∑ s : Fin 5, secRes sU1xTK hk0 (fzRect k0 m s) •
        KaehlerDifferential.D K (Sec sU1xTK W) (secRes sU1xTK hk0 (z5Rect k0 s)) := fun m => by
    have h := congrArg (kaehlerMap (secRes sU1xTK hk0)) (D_fRect k0 m)
    rw [kaehlerMap_D, map_add, kaehlerMap_smul, kaehlerMap_D, map_sum] at h
    simpa only [kaehlerMap_smul, kaehlerMap_D] using h
  have heul : ∀ m : Fin 6, ∑ s : Fin 5, (secRes sU1xTK hk0 ∘ v5Rect k0) s *
      secRes sU1xTK hk0 (fzRect k0 m s) = (gysinWt m : Sec sU1xTK W) * secRes sU1xTK hk0 (fRect k0 m) := fun m => by
    have h := congrArg (secRes sU1xTK hk0) (euler_fzRect k0 m)
    rw [map_sum, map_mul, map_natCast] at h
    simpa only [Function.comp_apply, map_mul] using h
  apply Subtype.ext
  rw [cupPieceGen_coe_refl sU1xTK cov80]
  have hL : deRhamSecRes sU1xTK (opensInter_le_awFront (q₁ := 1) (q₂ := 0) cov80.open_ α) 3
      (gysin80 3 1 ⟨rfl⟩ (α ∘ awFront 1 0)) =
      gysinB (K := K) (secRes sU1xTK hk0 ∘ fRect k0)
        (e80.symm (α 0)).1 (e80.symm (α 1)).1 := by
    rw [gysin80_31_eq (α ∘ awFront 1 0)]
    dsimp only [Function.comp_apply]
    have hu : ∀ m : Fin 2, IsUnit ((secRes sU1xTK
        ((opensInter_le cov80.open_ (α ∘ awFront 1 0) 0).trans (open80_le_rectOpen _)) ∘ fRect k0)
        (e80.symm (α (awFront 1 0 m))).1.castSucc) := fun m => by
      have hle := (opensInter_le cov80.open_ (α ∘ awFront 1 0) m).trans (open80_le_open20 _)
      have h1 := isUnit_cov6Gen_on_inter ((opensInter_le cov80.open_ (α ∘ awFront 1 0) 0).trans (open80_le_rectOpen _))
        (by rw [open24_castSucc_eq_open20]; exact hle)
      have hg : cov6Gen (fRect k0) (q5Rect k0) (e80.symm (α (awFront 1 0 m))).1.castSucc =
          fRect k0 (e80.symm (α (awFront 1 0 m))).1.castSucc := by
        generalize (e80.symm (α (awFront 1 0 m))).1 = r; fin_cases r <;> rfl
      change IsUnit (secRes sU1xTK _ (fRect k0 (e80.symm (α (awFront 1 0 m))).1.castSucc))
      rw [← hg]; exact h1
    change deRhamMap (secRes sU1xTK _) 3
        (gysinB (K := K) (secRes sU1xTK ((opensInter_le cov80.open_ (α ∘ awFront 1 0) 0).trans (open80_le_rectOpen _)) ∘ fRect k0)
          (e80.symm (α (awFront 1 0 0))).1 (e80.symm (α (awFront 1 0 1))).1) = _
    rw [gysinB_map (secRes sU1xTK _) _ (hu 0) (hu 1)]
    have hcf : (secRes sU1xTK (opensInter_le_awFront (q₁ := 1) (q₂ := 0) cov80.open_ α) ∘
        (secRes sU1xTK ((opensInter_le cov80.open_ (α ∘ awFront 1 0) 0).trans (open80_le_rectOpen _)) ∘ fRect k0)) =
        (secRes sU1xTK hk0 ∘ fRect k0) :=
      funext fun m => AlgHom.congr_fun (secRes_comp sU1xTK _ _) (fRect k0 m)
    rw [hcf]; rfl
  obtain ⟨c, hc⟩ := omega80_30_res_val hk0 (α ∘ awBack 1 0)
    (opensInter_le_awBack (q₁ := 1) (q₂ := 0) cov80.open_ α)
  rw [hL, hc, Algebra.mul_smul_comm,
    gysinB_mul_phiFormVal_eq_zero hvG hGdz (idxI (e80.symm (α 0)).2) ua0.unit⁻¹.1 ua0.val_inv_mul
      (secRes sU1xTK hk0 ∘ fRect k0) (secRes sU1xTK hk0 ∘ ftRect k0)
      (fun m s => secRes sU1xTK hk0 (fzRect k0 m s)) hDf heul
      (e80.symm (α 0)).1 (e80.symm (α 1)).1 _,
    smul_zero, zsmul_zero]; rfl

/-- Helper: all other bidegrees `(p, q)` with `p + q = 7` of `cechCup gysin80 omega80` vanish. -/
lemma cechCup80_gysin_omega_other {p q : ℕ} (hpq : PLift (p + q = 4 + 3))
    (h43 : ¬ (p = 4 ∧ q = 3)) (h52 : ¬ (p = 5 ∧ q = 2)) (h61 : ¬ (p = 6 ∧ q = 1))
    (α : Fin (q + 1) → Fin 80) :
    cechCup sU1xTK cov80 4 3 gysin80 omega80 p q hpq α = 0 := by
  rw [cechCupGen_apply sU1xTK cov80]
  refine Finset.sum_eq_zero fun p₁ _ => ?_
  split_ifs with hq₁
  · have hsum : p + q = 7 := hpq.down
    by_cases hL : (p₁.1 = 2 ∧ 4 - p₁.1 = 2) ∨ (p₁.1 = 3 ∧ 4 - p₁.1 = 1)
    · have hR : ¬ (p - p₁.1 = 3 ∧ q - (4 - p₁.1) = 0) ∧ ¬ (p - p₁.1 = 2 ∧ q - (4 - p₁.1) = 1) := by
        constructor <;> intro hr <;> rcases hL with ⟨hl1, hl2⟩ | ⟨hl1, hl2⟩
        · exact h52 ⟨by omega, by omega⟩
        · exact h61 ⟨by omega, by omega⟩
        · exact h43 ⟨by omega, by omega⟩
        · exact h52 ⟨by omega, by omega⟩
      exact cupPieceGen_zero_right sU1xTK cov80 _ _ _ _ α (omega80_eq_zero_of_ne ⟨by omega⟩ hR.1 hR.2)
    · have hL1 : ¬ (p₁.1 = 2 ∧ 4 - p₁.1 = 2) := fun h => hL (Or.inl h)
      have hL2 : ¬ (p₁.1 = 3 ∧ 4 - p₁.1 = 1) := fun h => hL (Or.inr h)
      exact cupPieceGen_zero_left sU1xTK cov80 _ _ _ _ α (gysin80_eq_zero_of_ne ⟨by omega⟩ hL1 hL2)
  · rfl

end FptGysinBindCup

end

theorem solution : FptGysinBindCup.GysinBindCupBeta80Bundle where
  beta80Scalar_res := FptGysinBindCup.beta80Scalar_res
  beta80Scalar_chart_change := FptGysinBindCup.beta80Scalar_chart_change
  beta80_eq_zero_of_ne := FptGysinBindCup.beta80_eq_zero_of_ne
  beta80_apply_eq_zero_of_ne := FptGysinBindCup.beta80_apply_eq_zero_of_ne
  cechCup80_gysin_omega_43 := FptGysinBindCup.cechCup80_gysin_omega_43
  cechCup80_gysin_omega_52 := FptGysinBindCup.cechCup80_gysin_omega_52
  cechCup80_gysin_omega_61 := FptGysinBindCup.cechCup80_gysin_omega_61
  cechCup80_gysin_omega_other := FptGysinBindCup.cechCup80_gysin_omega_other
