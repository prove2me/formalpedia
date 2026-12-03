-- Prove2me | solution 1 for HodgeComputer.FourPlusTwoResidual.Proof.gysinBindP3_aux_cup43
-- status  : ACCEPTED   (prove)
-- author  : @benediamond
-- created : 2026-12-02T18:56:26.639485+00:00
-- url     : https://prove2.me/submissions/f7a94255-d001-4663-a034-4d44f03d92c8

import Definitions.hex_88.hex_45.Def_HodgeComputerFPT_GysinBindP3_ArtClass
import Theorems.hex_a0.hex_93.Thm_HodgeComputer_FourPlusTwoResidual_Proof_gysinBindP3_mat_alg

set_option autoImplicit false

noncomputable section

open CategoryTheory AlgebraicGeometry Limits TopologicalSpace
open HodgeComputer.CechDeRham FptCech FptNormContactSeed FptNormContactMap FptGysinClass FptGysinBindAlg FptGysinBindChart
open scoped TensorProduct

namespace FptGysinBindP3

private lemma permDetR_id.{u} (R : Type u) [CommRing R] : permDetR R id = 1 :=
  HodgeComputer.FourPlusTwoResidual.Proof.gysinBindP3_mat_alg.{u, u}.permDetR_id R
private lemma permDetR_map.{u, v} {R : Type u} {S : Type v} [CommRing R] [CommRing S] (φ : R →+* S) (α : Fin 4 → Fin 4) :
    φ (permDetR R α) = permDetR S α :=
  HodgeComputer.FourPlusTwoResidual.Proof.gysinBindP3_mat_alg.{u, v}.permDetR_map φ α
private lemma permDetR_map_algHom.{u, v} {R : Type u} {S : Type v} [CommRing R] [CommRing S] [Algebra K R] [Algebra K S]
    (φ : R →ₐ[K] S) (α : Fin 4 → Fin 4) : φ (permDetR R α) = permDetR S α :=
  HodgeComputer.FourPlusTwoResidual.Proof.gysinBindP3_mat_alg.{u, v}.permDetR_map_algHom φ α
private lemma permDetR_eq_zero_of_not_injective.{u} {R : Type u} [CommRing R] {α : Fin 4 → Fin 4}
    (hα : ¬ Function.Injective α) : permDetR R α = 0 :=
  HodgeComputer.FourPlusTwoResidual.Proof.gysinBindP3_mat_alg.{u, u}.permDetR_eq_zero_of_not_injective hα
private lemma permDetR_of_perm.{u} {R : Type u} [CommRing R] (σ : Equiv.Perm (Fin 4)) :
    permDetR R σ = (Equiv.Perm.sign σ : R) :=
  HodgeComputer.FourPlusTwoResidual.Proof.gysinBindP3_mat_alg.{u, u}.permDetR_of_perm σ
private lemma bridge6_art_eq_zero_of_not_injective.{u} {A : Type u} [CommRing A]
    (f : Fin 6 → A) (q5 wu : A) {j : Fin 4 → Fin 4} (hj : ¬ Function.Injective j) :
    bridge6 f q5 wu (artIdx (j 0)) (artIdx (j 1)) (artIdx (j 2)) (artIdx (j 3)) = 0 :=
  HodgeComputer.FourPlusTwoResidual.Proof.gysinBindP3_mat_alg.{u, u}.bridge6_art_eq_zero_of_not_injective f q5 wu hj
private lemma bridge6_art_of_injective.{u} {A : Type u} [CommRing A]
    (f : Fin 6 → A) (q5 wu : A) {j : Fin 4 → Fin 4} (hj : Function.Injective j)
    (u0 : IsUnit (f 0)) (u1 : IsUnit (f 1)) (u4 : IsUnit (f 4)) (u5 : IsUnit q5) :
    bridge6 f q5 wu (artIdx (j 0)) (artIdx (j 1)) (artIdx (j 2)) (artIdx (j 3)) =
      permDetR A j * (f 3 * u0.unit⁻¹.1 * u1.unit⁻¹.1 * u4.unit⁻¹.1 * u5.unit⁻¹.1) :=
  HodgeComputer.FourPlusTwoResidual.Proof.gysinBindP3_mat_alg.{u, u}.bridge6_art_of_injective f q5 wu hj u0 u1 u4 u5
private lemma laplace_col0_comb_eq_zero.{u} {R : Type u} [CommRing R]
    (g : Fin 5 → R) (Q : Fin 5 → Fin 4 → R) (c : Fin 4 → R)
    (hcomb : ∀ r : Fin 5, g r = ∑ k : Fin 4, Q r k * c k) :
    ∑ m : Fin 5, (-1 : R) ^ m.1 * g m *
      Matrix.det (Matrix.of fun r k : Fin 4 => Q (m.succAbove r) k) = 0 :=
  HodgeComputer.FourPlusTwoResidual.Proof.gysinBindP3_mat_alg.{u, u}.laplace_col0_comb_eq_zero g Q c hcomb
private lemma p3Open_inf_eq_basicOpen (k ℓ : Fin 4) :
    p3Open ℓ ⊓ p3Open k = P3_K.basicOpen (secToΓ sP3 (p3Open k) (p3ChartSecEquiv k (p3CoordAlg k ℓ))) :=
  HodgeComputer.FourPlusTwoResidual.Proof.gysinBindP3_mat_alg.{0, 0}.p3Open_inf_eq_basicOpen k ℓ
private lemma ArtSysR1.d8_castAdd (S : ArtSysR1) (i : Fin 4) : S.d8 (i.castAdd 4) = S.N :=
  HodgeComputer.FourPlusTwoResidual.Proof.gysinBindP3_mat_alg.{0, 0}.d8_castAdd S i
private lemma ArtSysR1.g8_homog (S : ArtSysR1) (a : Fin 8) : (S.g8 a).IsHomogeneous (S.d8 a) :=
  HodgeComputer.FourPlusTwoResidual.Proof.gysinBindP3_mat_alg.{0, 0}.g8_homog S a
private lemma ArtSysR1.g8_eq_sum (S : ArtSysR1) (a : Fin 8) : S.g8 a = ∑ j : Fin 4, S.Q8 a j * S.f j :=
  HodgeComputer.FourPlusTwoResidual.Proof.gysinBindP3_mat_alg.{0, 0}.g8_eq_sum S a
private lemma ArtSysR1.detQ8_natAdd (S : ArtSysR1) (j : Fin 4 → Fin 4) :
    S.detQ8 (fun r => (j r).natAdd 4) = permDetR (MvPolynomial (Fin 4) R1) j :=
  HodgeComputer.FourPlusTwoResidual.Proof.gysinBindP3_mat_alg.{0, 0}.detQ8_natAdd S j
private lemma ArtSysR1.detQ8_castAdd (S : ArtSysR1) (i : Fin 4 → Fin 4) :
    S.detQ8 (fun r => (i r).castAdd 4) = permDetR (MvPolynomial (Fin 4) R1) i * S.A.det :=
  HodgeComputer.FourPlusTwoResidual.Proof.gysinBindP3_mat_alg.{0, 0}.detQ8_castAdd S i
private lemma ArtSysR1.P_mul_detQ8_homog (S : ArtSysR1) (P : MvPolynomial (Fin 4) R1)
    (hP : P.IsHomogeneous ((∑ j : Fin 4, S.d j) - 4)) (a : Fin 4 → Fin 8) :
    (P * S.detQ8 a).IsHomogeneous ((∑ r : Fin 4, S.d8 (a r)) - 4) ∧
      (P * S.detQ8 a = 0 ∨ 4 ≤ ∑ r : Fin 4, S.d8 (a r)) :=
  HodgeComputer.FourPlusTwoResidual.Proof.gysinBindP3_mat_alg.{0, 0}.P_mul_detQ8_homog S P hP a
private lemma ArtSysR1.isUnit_g8_on_inter (S : ArtSysR1) {k0 : Fin 4} {ak : Fin 8 × Fin 4} {W : U1_x_P3.Opens}
    (hk0 : W ≤ rectP3 k0) (hak : W ≤ S.open32 ak) :
    IsUnit (secRes sU1xP3 hk0 (dehomP3 k0 (S.g8 ak.1))) :=
  HodgeComputer.FourPlusTwoResidual.Proof.gysinBindP3_mat_alg.{0, 0}.isUnit_g8_on_inter S hk0 hak
private lemma ArtSysR1.cov32_opensInter_isLocalization (S : ArtSysR1) {q : ℕ} (α : Fin (q + 1) → Fin 32) :
    let k0 := (ArtSysR1.e32.symm (α 0)).2
    ∃ g : Sec sU1xP3 (rectP3 k0),
      letI : Algebra (Sec sU1xP3 (rectP3 k0)) (Sec sU1xP3 (opensInter S.cov32.open_ α)) :=
        (secRes sU1xP3 ((opensInter_le S.cov32.open_ α 0).trans (S.open32_le_rectP3 _))).toRingHom.toAlgebra
      IsLocalization.Away g (Sec sU1xP3 (opensInter S.cov32.open_ α)) :=
  HodgeComputer.FourPlusTwoResidual.Proof.gysinBindP3_mat_alg.{0, 0}.cov32_opensInter_isLocalization S α
private lemma ArtSysR1.matScalar_eq_of_isUnit (S : ArtSysR1) (P : MvPolynomial (Fin 4) R1) (k : Fin 4)
    {W : U1_x_P3.Opens} (hW : W ≤ rectP3 k) (a : Fin 4 → Fin 8)
    (hu : ∀ r : Fin 4, IsUnit (secRes sU1xP3 hW (dehomP3 k (S.g8 (a r))))) :
    S.matScalar P k hW a = secRes sU1xP3 hW (dehomP3 k (P * S.detQ8 a)) * ∏ r : Fin 4, (hu r).unit⁻¹.1 :=
  HodgeComputer.FourPlusTwoResidual.Proof.gysinBindP3_mat_alg.{0, 0}.matScalar_eq_of_isUnit S P k hW a hu
private lemma ArtSysR1.matScalar_res (S : ArtSysR1) (P : MvPolynomial (Fin 4) R1) (k : Fin 4)
    {W V : U1_x_P3.Opens} (hW : W ≤ rectP3 k) (hVW : V ≤ W) (a : Fin 4 → Fin 8)
    (hu : ∀ r : Fin 4, IsUnit (secRes sU1xP3 hW (dehomP3 k (S.g8 (a r))))) :
    secRes sU1xP3 hVW (S.matScalar P k hW a) = S.matScalar P k (hVW.trans hW) a :=
  HodgeComputer.FourPlusTwoResidual.Proof.gysinBindP3_mat_alg.{0, 0}.matScalar_res S P k hW hVW a hu
private lemma ArtSysR1.dtMulOmegaP3_matScalar_chart_change (S : ArtSysR1) (P : MvPolynomial (Fin 4) R1)
    (hP : P.IsHomogeneous ((∑ j : Fin 4, S.d j) - 4)) (k ℓ : Fin 4)
    {W : U1_x_P3.Opens} (hk : W ≤ rectP3 k) (hℓ : W ≤ rectP3 ℓ) (a : Fin 4 → Fin 8) :
    dtMulOmegaP3 ℓ hℓ (S.matScalar P ℓ hℓ a) = dtMulOmegaP3 k hk (S.matScalar P k hk a) :=
  HodgeComputer.FourPlusTwoResidual.Proof.gysinBindP3_mat_alg.{0, 0}.dtMulOmegaP3_matScalar_chart_change S P hP k ℓ hk hℓ a
private lemma ArtSysR1.matCocycle32_apply_eq_zero_of_ne (S : ArtSysR1) (P : MvPolynomial (Fin 4) R1)
    {p q : ℕ} (hpq : PLift (p + q = 7)) (hne : ¬ (p = 4 ∧ q = 3)) (α : Fin (q + 1) → Fin S.cov32.m) :
    S.matCocycle32 P p q hpq α = 0 :=
  HodgeComputer.FourPlusTwoResidual.Proof.gysinBindP3_mat_alg.{0, 0}.matCocycle32_apply_eq_zero_of_ne S P hpq hne α

lemma ArtSysR1.P_mul_detA_homog (S : ArtSysR1) (P : MvPolynomial (Fin 4) R1)
    (hP : P.IsHomogeneous ((∑ j : Fin 4, S.d j) - 4)) :
    (P * S.A.det).IsHomogeneous (4 * S.N - 4) := by
  have h1 := (S.P_mul_detQ8_homog P hP (fun r : Fin 4 => (id r).castAdd 4)).1
  rw [S.detQ8_castAdd id, permDetR_id, one_mul] at h1
  dsimp only [id_eq] at h1
  have hd8 : ∑ r : Fin 4, S.d8 (r.castAdd 4) = 4 * S.N := by
    simp only [S.d8_castAdd, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  rwa [hd8] at h1

def castForm_P3 {A : Type} [CommRing A] [Algebra K A] {p₁ p₂ : ℕ} (h : p₁ = p₂) :
    deRhamModule K A p₁ →ₗ[K] deRhamModule K A p₂ :=
  h ▸ LinearMap.id

lemma opensInter_finCongr_P3 {Z : Scheme.{0}} {m q₁ q₂ : ℕ} (V : Fin m → Z.Opens)
    (α : Fin (q₂ + 1) → Fin m) (h : q₁ + 1 = q₂ + 1) :
    opensInter V α = opensInter V (α ∘ finCongr h) := by
  apply Opens.ext; ext z
  change z ∈ opensInter V α ↔ z ∈ opensInter V (α ∘ finCongr h)
  simp only [mem_opensInter, Function.comp_apply]
  exact ⟨fun hz k => hz _, fun hz k => by
    have := hz ((finCongr h).symm k)
    simpa [Function.comp_apply] using this⟩

def cupPiece_P3 {Z : Scheme.{0}} (sZ : Z ⟶ SpecK) (U : FinAffineCover Z)
    {p₁ q₁ p₂ q₂ p q : ℕ} (hp : p₁ + p₂ = p) (hq : q₁ + q₂ = q)
    (x : cechObj sZ U.open_ p₁ q₁) (y : cechObj sZ U.open_ p₂ q₂)
    (α : Fin (q + 1) → Fin U.m) : deRhamSec sZ (U.inter α) p :=
  let γ : Fin (q₁ + q₂ + 1) → Fin U.m := α ∘ finCongr (by omega)
  (-1 : ℤ) ^ (q₁ * p₂) •
    castForm_P3 hp
      (deRhamSecRes sZ (le_of_eq (opensInter_finCongr_P3 U.open_ α (by omega))) (p₁ + p₂)
        (deRhamWedge K (Sec sZ (U.inter γ)) p₁ p₂
          (deRhamSecRes sZ (opensInter_le_awFront U.open_ γ) p₁ (x (γ ∘ awFront q₁ q₂)))
          (deRhamSecRes sZ (opensInter_le_awBack U.open_ γ) p₂ (y (γ ∘ awBack q₁ q₂)))))

lemma cechCup_apply_P3 {Z : Scheme.{0}} (sZ : Z ⟶ SpecK) (U : FinAffineCover Z) (m n : ℕ)
    (x : (cechDeRhamBicomplex sZ U).totObj m) (y : (cechDeRhamBicomplex sZ U).totObj n)
    (p q : ℕ) (h : PLift (p + q = m + n)) (α : Fin (q + 1) → Fin U.m) :
    cechCup sZ U m n x y p q h α =
      ∑ p₁ : Fin (p + 1),
        if hq₁ : p₁.1 ≤ m ∧ m - p₁.1 ≤ q then
          cupPiece_P3 sZ U (p₁ := p₁.1) (q₁ := m - p₁.1) (p₂ := p - p₁.1) (q₂ := q - (m - p₁.1))
            (by omega) (by omega)
            (x p₁.1 (m - p₁.1) ⟨by omega⟩)
            (y (p - p₁.1) (q - (m - p₁.1)) ⟨by have := h.down; omega⟩) α
        else 0 := rfl

lemma cupPiece_P3_zero_left {Z : Scheme.{0}} {sZ : Z ⟶ SpecK} (U : FinAffineCover Z)
    {p₁ q₁ p₂ q₂ p q : ℕ} (hp : p₁ + p₂ = p) (hq : q₁ + q₂ = q)
    (x : cechObj sZ U.open_ p₁ q₁) (y : cechObj sZ U.open_ p₂ q₂)
    (hx : ∀ γ, x γ = 0) (α : Fin (q + 1) → Fin U.m) :
    cupPiece_P3 sZ U hp hq x y α = 0 := by
  subst hp
  apply Subtype.ext
  change (-1 : ℤ) ^ (q₁ * p₂) • deRhamAlgMap _ (deRhamAlgMap _ (x _).1 * deRhamAlgMap _ (y _).1) = 0
  rw [hx, ZeroMemClass.coe_zero, map_zero, zero_mul, map_zero, smul_zero]

lemma cupPiece_P3_zero_right {Z : Scheme.{0}} {sZ : Z ⟶ SpecK} (U : FinAffineCover Z)
    {p₁ q₁ p₂ q₂ p q : ℕ} (hp : p₁ + p₂ = p) (hq : q₁ + q₂ = q)
    (x : cechObj sZ U.open_ p₁ q₁) (y : cechObj sZ U.open_ p₂ q₂)
    (hy : ∀ γ, y γ = 0) (α : Fin (q + 1) → Fin U.m) :
    cupPiece_P3 sZ U hp hq x y α = 0 := by
  subst hp
  apply Subtype.ext
  change (-1 : ℤ) ^ (q₁ * p₂) • deRhamAlgMap _ (deRhamAlgMap _ (x _).1 * deRhamAlgMap _ (y _).1) = 0
  rw [hy, ZeroMemClass.coe_zero, map_zero, mul_zero, map_zero, smul_zero]

lemma cupPiece_P3_coe {Z : Scheme.{0}} {sZ : Z ⟶ SpecK} (U : FinAffineCover Z)
    {p₁ q₁ p₂ q₂ p q : ℕ} (hp : p₁ + p₂ = p) (hq : q₁ + q₂ = q)
    (x : cechObj sZ U.open_ p₁ q₁) (y : cechObj sZ U.open_ p₂ q₂)
    (α : Fin (q + 1) → Fin U.m) :
    (cupPiece_P3 sZ U hp hq x y α).1 =
      (-1 : ℤ) ^ (q₁ * p₂) •
        (deRhamAlgMap (secRes sZ
            ((le_of_eq (opensInter_finCongr_P3 U.open_ α (by omega))).trans
              (opensInter_le_awFront U.open_ (α ∘ finCongr (by omega)))))
            (x ((α ∘ finCongr (by omega)) ∘ awFront q₁ q₂)).1 *
          deRhamAlgMap (secRes sZ
            ((le_of_eq (opensInter_finCongr_P3 U.open_ α (by omega))).trans
              (opensInter_le_awBack U.open_ (α ∘ finCongr (by omega)))))
            (y ((α ∘ finCongr (by omega)) ∘ awBack q₁ q₂)).1) := by
  subst hp
  let hq1 : q₁ + q₂ + 1 = q + 1 := by omega
  have hcomp : ∀ {O₁ O₂ O₃ : Z.Opens} (h1 : O₁ ≤ O₂) (h2 : O₂ ≤ O₃) (w : DeRhamAlg K (Sec sZ O₃)),
      deRhamAlgMap (secRes sZ h1) (deRhamAlgMap (secRes sZ h2) w) =
        deRhamAlgMap (secRes sZ (h1.trans h2)) w := fun h1 h2 w => by
    have := congrArg (fun φ => deRhamAlgMap φ w) (secRes_comp sZ h1 h2)
    simp only [deRhamAlgMap_comp, AlgHom.comp_apply] at this
    exact this
  change (-1 : ℤ) ^ (q₁ * p₂) •
    deRhamAlgMap (secRes sZ (le_of_eq (opensInter_finCongr_P3 U.open_ α hq1)))
      (deRhamAlgMap (secRes sZ (opensInter_le_awFront (q₁ := q₁) (q₂ := q₂) U.open_ (α ∘ finCongr hq1)))
          (x ((α ∘ finCongr hq1) ∘ awFront q₁ q₂)).1 *
       deRhamAlgMap (secRes sZ (opensInter_le_awBack (q₁ := q₁) (q₂ := q₂) U.open_ (α ∘ finCongr hq1)))
          (y ((α ∘ finCongr hq1) ∘ awBack q₁ q₂)).1) = _
  rw [map_mul, hcomp, hcomp]

lemma deRhamAlgMap_secRes_cech_congr_P3 {Z : Scheme.{0}} {sZ : Z ⟶ SpecK}
    {m p q : ℕ} (V : Fin m → Z.Opens) (c : cechObj sZ V p q)
    {O : Z.Opens} {α₁ α₂ : Fin (q + 1) → Fin m} (hα : α₁ = α₂)
    (h₁ : O ≤ opensInter V α₁) (h₂ : O ≤ opensInter V α₂) :
    deRhamAlgMap (secRes sZ h₁) (c α₁).1 = deRhamAlgMap (secRes sZ h₂) (c α₂).1 := by
  subst hα; rfl

/-- Abstract fast evaluation of `cechCup 1 6 X Y` outside `(4, 3)` when `X` lives in `(1, 0)` and
`Y` lives in `(3, 3)`. -/
lemma cechCup_10_33_eq_zero_of_ne {Z : Scheme.{0}} {sZ : Z ⟶ SpecK} (U : FinAffineCover Z)
    (X : (cechDeRhamBicomplex sZ U).totObj 1)
    (Y : (cechDeRhamBicomplex sZ U).totObj 6)
    (hX : ∀ {a b : ℕ} (hab : PLift (a + b = 1)), ¬ (a = 1 ∧ b = 0) → ∀ γ, X a b hab γ = 0)
    (hY : ∀ {a b : ℕ} (hab : PLift (a + b = 6)), ¬ (a = 3 ∧ b = 3) → ∀ γ, Y a b hab γ = 0)
    {p q : ℕ} (hpq : PLift (p + q = 1 + 6)) (hne : ¬ (p = 4 ∧ q = 3))
    (α : Fin (q + 1) → Fin U.m) :
    cechCup sZ U 1 6 X Y p q hpq α = 0 := by
  rw [cechCup_apply_P3]
  refine Finset.sum_eq_zero fun p₁ _ => ?_
  split_ifs with hq₁
  · by_cases h1 : p₁.1 = 1 ∧ 1 - p₁.1 = 0
    · exact cupPiece_P3_zero_right U _ _ _ _
        (hY ⟨by have := hpq.down; omega⟩ (by have := hpq.down; omega)) α
    · exact cupPiece_P3_zero_left U _ _ _ _ (hX ⟨by omega⟩ h1) α
  · rfl

/-- Abstract fast evaluation of `cechCup 1 6 X Y` at `(4, 3)` when `X` lives in `(1, 0)`. -/
lemma cechCup_10_33_43 {Z : Scheme.{0}} {sZ : Z ⟶ SpecK} (U : FinAffineCover Z)
    (X : (cechDeRhamBicomplex sZ U).totObj 1)
    (Y : (cechDeRhamBicomplex sZ U).totObj 6)
    (hX01 : ∀ γ, X 0 1 ⟨rfl⟩ γ = 0)
    (α : Fin 4 → Fin U.m) :
    cechCup sZ U 1 6 X Y 4 3 ⟨rfl⟩ α =
      deRhamWedge K (Sec sZ (U.inter α)) 1 3
        (deRhamSecRes sZ (opensInter_le_awFront (q₁ := 0) (q₂ := 3) U.open_ α) 1 (X 1 0 ⟨rfl⟩ (α ∘ awFront 0 3)))
        (deRhamSecRes sZ (opensInter_le_awBack (q₁ := 0) (q₂ := 3) U.open_ α) 3 (Y 3 3 ⟨rfl⟩ (α ∘ awBack 0 3))) := by
  rw [cechCup_apply_P3, Finset.sum_eq_single (1 : Fin 5)]
  · rw [dif_pos (⟨Nat.le_refl 1, by decide⟩ : (1 : Fin 5).1 ≤ 1 ∧ 1 - (1 : Fin 5).1 ≤ 3)]
    apply Subtype.ext
    have hcoe := cupPiece_P3_coe U (p₁ := 1) (q₁ := 0) (p₂ := 3) (q₂ := 3) rfl rfl
      (X 1 0 ⟨rfl⟩) (Y 3 3 ⟨rfl⟩) α
    change (cupPiece_P3 sZ U (p₁ := 1) (q₁ := 0) (p₂ := 3) (q₂ := 3) rfl rfl
        (X 1 0 ⟨rfl⟩) (Y 3 3 ⟨rfl⟩) α).1 = _
    have h1z : ∀ x : DeRhamAlg K (Sec sZ (U.inter α)), ((-1 : ℤ) ^ (0 * 3)) • x = x := fun x => by
      have hp0 : ((-1 : ℤ) ^ (0 * 3)) = 1 := by decide
      rw [hp0, one_zsmul]
    refine hcoe.trans ((h1z _).trans ?_)
    have hγ : α ∘ finCongr (rfl : 0 + 3 + 1 = 3 + 1) = α := by funext k; rfl
    change deRhamAlgMap _ _ * deRhamAlgMap _ _ =
      deRhamAlgMap (secRes sZ (opensInter_le_awFront (q₁ := 0) (q₂ := 3) U.open_ α))
        (X 1 0 ⟨rfl⟩ (α ∘ awFront 0 3)).1 *
      deRhamAlgMap (secRes sZ (opensInter_le_awBack (q₁ := 0) (q₂ := 3) U.open_ α))
        (Y 3 3 ⟨rfl⟩ (α ∘ awBack 0 3)).1
    exact congrArg₂ (· * ·)
      (deRhamAlgMap_secRes_cech_congr_P3 U.open_ (X 1 0 ⟨rfl⟩) (congrArg (· ∘ awFront 0 3) hγ) _ _)
      (deRhamAlgMap_secRes_cech_congr_P3 U.open_ (Y 3 3 ⟨rfl⟩) (congrArg (· ∘ awBack 0 3) hγ) _ _)
  · intro p₁ _ hp1
    split_ifs with hq₁
    · have hp1_zero : p₁.1 = 0 := by
        have h1 : p₁.1 ≠ 1 := fun h => hp1 (Fin.ext h)
        omega
      have hsub : ∀ (a : ℕ) (ha : a = 0) (γ : Fin (1 - a + 1) → Fin U.m),
          X a (1 - a) ⟨by omega⟩ γ = 0 := fun a ha => by
        subst ha; exact hX01
      exact cupPiece_P3_zero_left U _ _ _ _ (hsub p₁.1 hp1_zero) α
    · rfl
  · intro hnot; exact (hnot (Finset.mem_univ _)).elim

end FptGysinBindP3

end

theorem solution : FptGysinBindP3.GysinBindP3Cup43AuxBundle where
  P_mul_detA_homog := FptGysinBindP3.ArtSysR1.P_mul_detA_homog
  cechCup_10_33_eq_zero_of_ne := fun {_} _ => FptGysinBindP3.cechCup_10_33_eq_zero_of_ne
  cechCup_10_33_43 := FptGysinBindP3.cechCup_10_33_43
