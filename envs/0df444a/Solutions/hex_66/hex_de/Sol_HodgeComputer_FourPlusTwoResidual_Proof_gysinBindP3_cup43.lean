-- Prove2me | solution 1 for HodgeComputer.FourPlusTwoResidual.Proof.gysinBindP3_cup43
-- status  : ACCEPTED   (prove)
-- author  : @benediamond
-- created : 2026-12-02T18:57:21.85648+00:00
-- url     : https://prove2.me/submissions/281de636-aef6-4afa-a787-fb4c4579e428

import Definitions.hex_88.hex_45.Def_HodgeComputerFPT_GysinBindP3_ArtClass
import Theorems.hex_a0.hex_93.Thm_HodgeComputer_FourPlusTwoResidual_Proof_gysinBindP3_mat_alg
import Theorems.hex_3b.hex_2b.Thm_HodgeComputer_FourPlusTwoResidual_Proof_gysinBindP3_stdeuler_aux
import Theorems.hex_b8.hex_35.Thm_HodgeComputer_FourPlusTwoResidual_Proof_gysinBindP3_aux_cup43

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

private lemma p3Chart_overlap (k ℓ : Fin 4) :
    let W := p3Open k ⊓ p3Open ℓ
    let hk : W ≤ p3Open k := inf_le_left
    let hℓ : W ≤ p3Open ℓ := inf_le_right
    let resk := secRes sP3 hk
    let resℓ := secRes sP3 hℓ
    let L := resℓ (p3ChartSecEquiv ℓ (p3CoordAlg ℓ k))
    let Linv := resk (p3ChartSecEquiv k (p3CoordAlg k ℓ))
    L * Linv = 1 ∧
    (∀ j : Fin 4, resℓ (p3ChartSecEquiv ℓ (p3CoordAlg ℓ j)) =
      L * resk (p3ChartSecEquiv k (p3CoordAlg k j))) :=
  HodgeComputer.FourPlusTwoResidual.Proof.gysinBindP3_part1.p3Chart_overlap k ℓ
private lemma fromR1P3_eq_on_overlap (k ℓ : Fin 4) {W : U1_x_P3.Opens} (hk : W ≤ rectP3 k) (hℓ : W ≤ rectP3 ℓ) (a : R1) :
    secRes sU1xP3 hℓ (fromR1P3 ℓ a) = secRes sU1xP3 hk (fromR1P3 k a) :=
  HodgeComputer.FourPlusTwoResidual.Proof.gysinBindP3_part1.fromR1P3_eq_on_overlap k ℓ hk hℓ a
private lemma coordP3_self (k : Fin 4) : coordP3 k k = 1 :=
  HodgeComputer.FourPlusTwoResidual.Proof.gysinBindP3_part1.coordP3_self k
private lemma dehomP3_X (k j : Fin 4) : dehomP3 k (MvPolynomial.X j) = coordP3 k j :=
  HodgeComputer.FourPlusTwoResidual.Proof.gysinBindP3_part1.dehomP3_X k j
private lemma dehomP3_X_self (k : Fin 4) : dehomP3 k (MvPolynomial.X k) = 1 :=
  HodgeComputer.FourPlusTwoResidual.Proof.gysinBindP3_part1.dehomP3_X_self k
private lemma dehomP3_C (k : Fin 4) (a : R1) : dehomP3 k (MvPolynomial.C a) = fromR1P3 k a :=
  HodgeComputer.FourPlusTwoResidual.Proof.gysinBindP3_part1.dehomP3_C k a
private lemma coordP3_overlap (k ℓ : Fin 4) {W : U1_x_P3.Opens} (hk : W ≤ rectP3 k) (hℓ : W ≤ rectP3 ℓ) :
    let L := secRes sU1xP3 hℓ (coordP3 ℓ k)
    let Linv := secRes sU1xP3 hk (coordP3 k ℓ)
    L * Linv = 1 ∧
    (∀ j : Fin 4, secRes sU1xP3 hℓ (coordP3 ℓ j) = L * secRes sU1xP3 hk (coordP3 k j)) :=
  HodgeComputer.FourPlusTwoResidual.Proof.gysinBindP3_part1.coordP3_overlap k ℓ hk hℓ
private lemma dehomP3_homog_trans (k ℓ : Fin 4) {W : U1_x_P3.Opens} (hk : W ≤ rectP3 k) (hℓ : W ≤ rectP3 ℓ)
    {d : ℕ} {P : MvPolynomial (Fin 4) R1} (hP : P.IsHomogeneous d) :
    secRes sU1xP3 hℓ (dehomP3 ℓ P) =
      (secRes sU1xP3 hℓ (coordP3 ℓ k)) ^ d * secRes sU1xP3 hk (dehomP3 k P) :=
  HodgeComputer.FourPlusTwoResidual.Proof.gysinBindP3_part1.dehomP3_homog_trans k ℓ hk hℓ hP
private lemma piTK_preimage_p3Open (k : Fin 4) : piTK ⁻¹ᵁ p3Open k = tkOpen4 k :=
  HodgeComputer.FourPlusTwoResidual.Proof.gysinBindP3_part1.piTK_preimage_p3Open k
private lemma idPiU1_preimage_rectP3 (k : Fin 4) : idPiU1 ⁻¹ᵁ rectP3 k = rectOpen k :=
  HodgeComputer.FourPlusTwoResidual.Proof.gysinBindP3_part1.idPiU1_preimage_rectP3 k
private lemma secPullback_idPiU1_fromR1P3 (k : Fin 4) (a : R1) :
    secPullback idPiU1_comp_sU1xP3 (le_of_eq (idPiU1_preimage_rectP3 k).symm) (fromR1P3 k a) = fromR1 k a :=
  HodgeComputer.FourPlusTwoResidual.Proof.gysinBindP3_part1.secPullback_idPiU1_fromR1P3 k a
private lemma secPullback_idPiU1_coordP3 (k j : Fin 4) :
    secPullback idPiU1_comp_sU1xP3 (le_of_eq (idPiU1_preimage_rectP3 k).symm) (coordP3 k j) = coordRect k j :=
  HodgeComputer.FourPlusTwoResidual.Proof.gysinBindP3_part1.secPullback_idPiU1_coordP3 k j
private lemma secPullback_idPiU1_dehomP3 (k : Fin 4) (P : MvPolynomial (Fin 4) R1) :
    secPullback idPiU1_comp_sU1xP3 (le_of_eq (idPiU1_preimage_rectP3 k).symm) (dehomP3 k P) = dehom k P :=
  HodgeComputer.FourPlusTwoResidual.Proof.gysinBindP3_part1.secPullback_idPiU1_dehomP3 k P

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

private lemma stdEulerScalar_eq_of_isUnit (N : ℕ) (e : Fin 4 →₀ ℕ) (k : Fin 4) {W : P3_K.Opens}
    (hW : W ≤ p3Open k) (α : Fin 4 → Fin 4)
    (hu : ∀ r : Fin 4, IsUnit (secRes sP3 hW (p3ChartSecEquiv k (p3CoordAlg k (α r))) ^ N)) :
    stdEulerScalar N e k hW α =
      (permDetR (Sec sP3 W) α * ∏ j : Fin 4, secRes sP3 hW (p3ChartSecEquiv k (p3CoordAlg k j)) ^ e j) *
        ∏ r : Fin 4, (hu r).unit⁻¹.1 :=
  HodgeComputer.FourPlusTwoResidual.Proof.gysinBindP3_stdeuler_aux.stdEulerScalar_eq_of_isUnit N e k hW α hu

private lemma cechCup_10_33_43 {Z : Scheme.{0}} {sZ : Z ⟶ SpecK} (U : FinAffineCover Z)
    (X : (cechDeRhamBicomplex sZ U).totObj 1)
    (Y : (cechDeRhamBicomplex sZ U).totObj 6)
    (hX01 : ∀ γ, X 0 1 ⟨rfl⟩ γ = 0)
    (α : Fin 4 → Fin U.m) :
    cechCup sZ U 1 6 X Y 4 3 ⟨rfl⟩ α =
      deRhamWedge K (Sec sZ (U.inter α)) 1 3
        (deRhamSecRes sZ (opensInter_le_awFront (q₁ := 0) (q₂ := 3) U.open_ α) 1 (X 1 0 ⟨rfl⟩ (α ∘ awFront 0 3)))
        (deRhamSecRes sZ (opensInter_le_awBack (q₁ := 0) (q₂ := 3) U.open_ α) 3 (Y 3 3 ⟨rfl⟩ (α ∘ awBack 0 3))) :=
  HodgeComputer.FourPlusTwoResidual.Proof.gysinBindP3_aux_cup43.cechCup_10_33_43 U X Y hX01 α

private lemma deRhamAlgMap_secRes_cech_congr_P3 {Z : Scheme.{0}} {sZ : Z ⟶ SpecK}
    {m p q : ℕ} (V : Fin m → Z.Opens) (c : cechObj sZ V p q)
    {O : Z.Opens} {α₁ α₂ : Fin (q + 1) → Fin m} (hα : α₁ = α₂)
    (h₁ : O ≤ opensInter V α₁) (h₂ : O ≤ opensInter V α₂) :
    deRhamAlgMap (secRes sZ h₁) (c α₁).1 = deRhamAlgMap (secRes sZ h₂) (c α₂).1 := by
  subst hα; rfl

private lemma artClassU1xP3_cup_43_P1 (c : R1) (α : Fin 4 → Fin 4) :
    let P1 := pullbackChainMap prodDataU1xP3.h₁ rectP3Cover curveU1Cover1 (fun _ => 0)
      (fun k => prodRect_le_fst prodDataU1xP3.π₁ prodDataU1xP3.π₂ ⊤ (p3Open k))
    let k0 := α 0
    let X1 : (cechDeRhamBicomplex sU1xP3 rectP3Cover).totObj 1 :=
      P1.f (Int.ofNat 1) (r1OneFormCocycle c :
        (cechDeRhamComplex (curveU1.ι ≫ sC) curveU1Cover1).obj (Int.ofNat 1))
    let hk0_front : opensInter rectP3Cover.open_ (α ∘ awFront 0 3) ≤ rectP3 k0 :=
      opensInter_le rectP3Cover.open_ (α ∘ awFront 0 3) 0
    X1 1 0 ⟨rfl⟩ (α ∘ awFront 0 3) =
      deRhamSecRes sU1xP3 hk0_front 1
        ⟨fromR1P3 k0 c • ExteriorAlgebra.ι _ (KaehlerDifferential.D K _ (tP3 k0)),
          Submodule.smul_mem _ _ (by simp)⟩ := by
  intro P1 k0 X1 hk0_front
  have hP1 : X1 1 0 ⟨rfl⟩ (α ∘ awFront 0 3) =
      deRhamSecRes sU1xP3 hk0_front 1
        ⟨fromR1P3 k0 c • ExteriorAlgebra.ι _ (KaehlerDifferential.D K _ (tP3 k0)),
          Submodule.smul_mem _ _ (by simp)⟩ := by
    apply Subtype.ext
    let V1 := opensInter curveU1Cover1.open_ ((fun _ : Fin 4 => (0 : Fin 1)) ∘ (α ∘ awFront 0 3))
    have hV1 : V1 ≤ ⊤ := opensInter_le curveU1Cover1.open_ _ 0
    have hW1 : opensInter rectP3Cover.open_ (α ∘ awFront 0 3) ≤ prodDataU1xP3.π₁ ⁻¹ᵁ V1 := by
      intro x hx
      change prodDataU1xP3.π₁ x ∈ opensInter curveU1Cover1.open_ _
      rw [mem_opensInter]
      intro m
      exact (prodRect_le_fst prodDataU1xP3.π₁ prodDataU1xP3.π₂ ⊤ (p3Open _))
        (opensInter_le rectP3Cover.open_ (α ∘ awFront 0 3) m hx)
    change deRhamAlgMap (secPullback prodDataU1xP3.h₁ hW1)
        (deRhamAlgMap (secRes (curveU1.ι ≫ sC) hV1) (r1OneFormSec c).1) =
      deRhamAlgMap (secRes sU1xP3 hk0_front) _
    have h1 : ∀ a : R1,
        secPullback prodDataU1xP3.h₁ hW1 (secRes (curveU1.ι ≫ sC) hV1 (r1SecEquiv a)) =
          secRes sU1xP3 hk0_front (fromR1P3 k0 a) := fun a => by
      rw [secPullback_secRes_apply]
      exact (secRes_secPullback_apply prodDataU1xP3.h₁
        (prodRect_le_fst prodDataU1xP3.π₁ prodDataU1xP3.π₂ ⊤ (p3Open k0)) hk0_front (r1SecEquiv a)).symm
    dsimp only [r1OneFormSec]
    rw [deRhamAlgMap_smul, deRhamAlgMap_smul, deRhamAlgMap_smul,
      deRhamAlgMap_ι, deRhamAlgMap_ι, deRhamAlgMap_ι,
      kaehlerMap_D, kaehlerMap_D, kaehlerMap_D, h1 c, h1 tParamR1]
    rfl
  exact hP1

private lemma artClassU1xP3_cup_43_P2 (S : ArtSysR1) (e : Fin 4 →₀ ℕ) (α : Fin 4 → Fin 4) :
    let P2 := pullbackChainMap prodDataU1xP3.h₂ rectP3Cover p3StdCover id
      (fun k => prodRect_le_snd prodDataU1xP3.π₁ prodDataU1xP3.π₂ ⊤ (p3Open k))
    let k0 := α 0
    let W := opensInter rectP3Cover.open_ α
    let hk0 : W ≤ rectP3 k0 := opensInter_le rectP3Cover.open_ α 0
    let hu : ∀ r : Fin 4, IsUnit (secRes sU1xP3 hk0 (coordP3 k0 (α r)) ^ S.N) := fun r => by
      have hle : opensInter rectP3Cover.open_ α ≤ S.open32 ((α r).castAdd 4, α r) := by
        have h0 : opensInter rectP3Cover.open_ α ≤ rectP3 (α r) := opensInter_le rectP3Cover.open_ α r
        rwa [← S.open32_std_eq_rectP3 (α r)] at h0
      have h1 := S.isUnit_g8_on_inter (ak := ((α r).castAdd 4, α r)) hk0 hle
      simpa only [S.g8_castAdd, map_pow, dehomP3_X] using h1
    let Y2 : (cechDeRhamBicomplex sU1xP3 rectP3Cover).totObj 6 :=
      P2.f (Int.ofNat 6) (stdEulerCocycle S.N e :
        (cechDeRhamComplex sP3 p3StdCover).obj (Int.ofNat 6))
    Y2 3 3 ⟨rfl⟩ α =
      ((permDetR (Sec sU1xP3 W) α * ∏ j : Fin 4, secRes sU1xP3 hk0 (coordP3 k0 j) ^ e j) *
        ∏ r : Fin 4, (hu r).unit⁻¹.1) • deRhamSecRes sU1xP3 hk0 3 (omegaP3Rect k0) := by
  intro P2 k0 W hk0 hu Y2
  have hP2_le : W ≤ prodDataU1xP3.π₂ ⁻¹ᵁ opensInter p3StdCover.open_ α := by
    intro x hx; change prodDataU1xP3.π₂ x ∈ opensInter p3StdCover.open_ α
    rw [mem_opensInter]; intro m
    exact (prodRect_le_snd prodDataU1xP3.π₁ prodDataU1xP3.π₂ ⊤ (p3Open (α m)))
      (opensInter_le rectP3Cover.open_ α m hx)
  have hP2_coord : ∀ j : Fin 4,
      secPullback prodDataU1xP3.h₂ hP2_le
          (secRes sP3 (opensInter_le p3StdCover.open_ α 0) (p3ChartSecEquiv k0 (p3CoordAlg k0 j))) =
        secRes sU1xP3 hk0 (coordP3 k0 j) := fun j => by
    rw [secPullback_secRes_apply]
    change secPullback prodDataU1xP3.h₂ _ (p3ChartSecEquiv k0 (p3CoordAlg k0 j)) =
      secRes sU1xP3 hk0 (secPullback prodDataU1xP3.h₂ _ (p3ChartSecEquiv k0 (p3CoordAlg k0 j)))
    rw [secRes_secPullback_apply]
  have hP2_om : deRhamMap (secPullback prodDataU1xP3.h₂ hP2_le) 3
        (deRhamSecRes sP3 (opensInter_le p3StdCover.open_ α 0) 3 (omegaP3_P3 k0)) =
      deRhamSecRes sU1xP3 hk0 3 (omegaP3Rect k0) := by
    have hcomm : (secPullback prodDataU1xP3.h₂ hP2_le).comp (secRes sP3 (opensInter_le p3StdCover.open_ α 0)) =
        (secRes sU1xP3 hk0).comp (secPullback prodDataU1xP3.h₂
          (prodRect_le_snd prodDataU1xP3.π₁ prodDataU1xP3.π₂ ⊤ (p3Open k0))) := by
      ext x; exact (secPullback_secRes_apply prodDataU1xP3.h₂ _ _ x).trans
        (secRes_secPullback_apply prodDataU1xP3.h₂ _ _ x).symm
    have h1 := LinearMap.congr_fun
      (deRhamMap_comp (secPullback prodDataU1xP3.h₂ hP2_le)
        (secRes sP3 (opensInter_le p3StdCover.open_ α 0)) 3) (omegaP3_P3 k0)
    have h2 := LinearMap.congr_fun
      (deRhamMap_comp (secRes sU1xP3 hk0)
        (secPullback prodDataU1xP3.h₂ (prodRect_le_snd prodDataU1xP3.π₁ prodDataU1xP3.π₂ ⊤ (p3Open k0))) 3)
      (omegaP3_P3 k0)
    change ((deRhamMap (secPullback prodDataU1xP3.h₂ hP2_le) 3).comp
      (deRhamMap (secRes sP3 (opensInter_le p3StdCover.open_ α 0)) 3)) (omegaP3_P3 k0) = _
    rw [← h1, hcomm, h2]; rfl
  have hu_p3 : ∀ r : Fin 4,
      IsUnit (secRes sP3 (opensInter_le p3StdCover.open_ α 0) (p3ChartSecEquiv k0 (p3CoordAlg k0 (α r))) ^ S.N) :=
    fun r => (isUnit_p3Coord_on_inter (opensInter_le p3StdCover.open_ α 0)
      (opensInter_le p3StdCover.open_ α r)).pow S.N
  have hP2_inv : ∀ r : Fin 4,
      secPullback prodDataU1xP3.h₂ hP2_le (hu_p3 r).unit⁻¹.1 = (hu r).unit⁻¹.1 := fun r => by
    have h := congrArg (secPullback prodDataU1xP3.h₂ hP2_le) (hu_p3 r).val_inv_mul
    rw [map_mul, map_pow, hP2_coord (α r), map_one] at h
    exact (hu r).mul_right_cancel (h.trans (hu r).val_inv_mul.symm)
  have hP2_val : Y2 3 3 ⟨rfl⟩ α =
      ((permDetR (Sec sU1xP3 W) α * ∏ j : Fin 4, secRes sU1xP3 hk0 (coordP3 k0 j) ^ e j) *
        ∏ r : Fin 4, (hu r).unit⁻¹.1) • deRhamSecRes sU1xP3 hk0 3 (omegaP3Rect k0) := by
    change deRhamMap (secPullback prodDataU1xP3.h₂ hP2_le) 3 (stdEulerCocycle S.N e 3 3 ⟨rfl⟩ α) = _
    unfold stdEulerCocycle
    rw [dif_pos ⟨rfl, rfl⟩]; dsimp only
    rw [stdEulerScalar_eq_of_isUnit S.N e k0 _ α hu_p3, deRhamMap_smul, hP2_om,
      map_mul, map_mul, permDetR_map_algHom (secPullback prodDataU1xP3.h₂ hP2_le), map_prod, map_prod]
    congr 1
    exact congrArg₂ (· * ·)
      (congrArg (_ * ·) (Finset.prod_congr rfl fun j _ => by rw [map_pow, hP2_coord j]))
      (Finset.prod_congr rfl fun r _ => hP2_inv r)
  exact hP2_val

lemma artClassU1xP3_cup_43 (S : ArtSysR1) (c : R1) (e : Fin 4 →₀ ℕ) (α : Fin 4 → Fin 4) :
    let P1 := pullbackChainMap prodDataU1xP3.h₁ rectP3Cover curveU1Cover1 (fun _ => 0)
      (fun k => prodRect_le_fst prodDataU1xP3.π₁ prodDataU1xP3.π₂ ⊤ (p3Open k))
    let P2 := pullbackChainMap prodDataU1xP3.h₂ rectP3Cover p3StdCover id
      (fun k => prodRect_le_snd prodDataU1xP3.π₁ prodDataU1xP3.π₂ ⊤ (p3Open k))
    let k0 := α 0
    let W := opensInter rectP3Cover.open_ α
    let hk0 : W ≤ rectP3 k0 := opensInter_le rectP3Cover.open_ α 0
    let hu : ∀ r : Fin 4, IsUnit (secRes sU1xP3 hk0 (coordP3 k0 (α r)) ^ S.N) := fun r => by
      have hle : opensInter rectP3Cover.open_ α ≤ S.open32 ((α r).castAdd 4, α r) := by
        have h0 : opensInter rectP3Cover.open_ α ≤ rectP3 (α r) := opensInter_le rectP3Cover.open_ α r
        rwa [← S.open32_std_eq_rectP3 (α r)] at h0
      have h1 := S.isUnit_g8_on_inter (ak := ((α r).castAdd 4, α r)) hk0 hle
      simpa only [S.g8_castAdd, map_pow, dehomP3_X] using h1
    cechCup sU1xP3 rectP3Cover 1 6
        (P1.f (Int.ofNat 1) (r1OneFormCocycle c :
          (cechDeRhamComplex (curveU1.ι ≫ sC) curveU1Cover1).obj (Int.ofNat 1)))
        (P2.f (Int.ofNat 6) (stdEulerCocycle S.N e :
          (cechDeRhamComplex sP3 p3StdCover).obj (Int.ofNat 6))) 4 3 ⟨rfl⟩ α =
      dtMulOmegaP3 k0 hk0
        (secRes sU1xP3 hk0 (fromR1P3 k0 c) *
          ((permDetR (Sec sU1xP3 W) α * ∏ j : Fin 4, secRes sU1xP3 hk0 (coordP3 k0 j) ^ e j) *
            ∏ r : Fin 4, (hu r).unit⁻¹.1)) := by
  intro P1 P2 k0 W hk0 hu
  let X1 : (cechDeRhamBicomplex sU1xP3 rectP3Cover).totObj 1 :=
    P1.f (Int.ofNat 1) (r1OneFormCocycle c :
      (cechDeRhamComplex (curveU1.ι ≫ sC) curveU1Cover1).obj (Int.ofNat 1))
  let Y2 : (cechDeRhamBicomplex sU1xP3 rectP3Cover).totObj 6 :=
    P2.f (Int.ofNat 6) (stdEulerCocycle S.N e :
      (cechDeRhamComplex sP3 p3StdCover).obj (Int.ofNat 6))
  change cechCup sU1xP3 rectP3Cover 1 6 X1 Y2 4 3 ⟨rfl⟩ α = _
  rw [cechCup_10_33_43 rectP3Cover X1 Y2
    (fun γ => by
      change deRhamMap _ _ (r1OneFormCocycle c 0 1 ⟨rfl⟩ _) = 0
      rw [r1OneFormCocycle_apply_eq_zero_of_ne c ⟨rfl⟩ (by decide), map_zero]) α]
  apply Subtype.ext
  have hk0_front : opensInter rectP3Cover.open_ (α ∘ awFront 0 3) ≤ rectP3 k0 :=
    opensInter_le rectP3Cover.open_ (α ∘ awFront 0 3) 0
  have hP1 : X1 1 0 ⟨rfl⟩ (α ∘ awFront 0 3) =
      deRhamSecRes sU1xP3 hk0_front 1
        ⟨fromR1P3 k0 c • ExteriorAlgebra.ι _ (KaehlerDifferential.D K _ (tP3 k0)),
          Submodule.smul_mem _ _ (by simp)⟩ :=
    artClassU1xP3_cup_43_P1 c α
  have hP2_val : Y2 3 3 ⟨rfl⟩ α =
      ((permDetR (Sec sU1xP3 W) α * ∏ j : Fin 4, secRes sU1xP3 hk0 (coordP3 k0 j) ^ e j) *
        ∏ r : Fin 4, (hu r).unit⁻¹.1) • deRhamSecRes sU1xP3 hk0 3 (omegaP3Rect k0) :=
    artClassU1xP3_cup_43_P2 S e α
  have hback : α ∘ awBack 0 3 = α := funext fun r => congrArg α (Fin.ext (Nat.zero_add r.1))
  have hres2 : (deRhamSecRes sU1xP3 (opensInter_le_awBack (q₁ := 0) (q₂ := 3) rectP3Cover.open_ α) 3
        (Y2 3 3 ⟨rfl⟩ (α ∘ awBack 0 3))).1 =
      ((permDetR (Sec sU1xP3 W) α * ∏ j : Fin 4, secRes sU1xP3 hk0 (coordP3 k0 j) ^ e j) *
        ∏ r : Fin 4, (hu r).unit⁻¹.1) • (deRhamSecRes sU1xP3 hk0 3 (omegaP3Rect k0)).1 := by
    have hcongr := deRhamAlgMap_secRes_cech_congr_P3 rectP3Cover.open_ (Y2 3 3 ⟨rfl⟩) hback
      (opensInter_le_awBack (q₁ := 0) (q₂ := 3) rectP3Cover.open_ α) (le_refl W)
    change deRhamAlgMap (secRes sU1xP3 (opensInter_le_awBack (q₁ := 0) (q₂ := 3) rectP3Cover.open_ α))
      (Y2 3 3 ⟨rfl⟩ (α ∘ awBack 0 3)).1 = _
    rw [hcongr, hP2_val]
    change (deRhamMap (secRes sU1xP3 (le_refl W)) 3 _).1 = _
    rw [secRes_id, deRhamMap_id]; rfl
  change (deRhamSecRes sU1xP3 (opensInter_le_awFront (q₁ := 0) (q₂ := 3) rectP3Cover.open_ α) 1
      (X1 1 0 ⟨rfl⟩ (α ∘ awFront 0 3))).1 *
      (deRhamSecRes sU1xP3 (opensInter_le_awBack (q₁ := 0) (q₂ := 3) rectP3Cover.open_ α) 3
      (Y2 3 3 ⟨rfl⟩ (α ∘ awBack 0 3))).1 = _
  rw [hP1]
  have hres1 : (deRhamSecRes sU1xP3 (opensInter_le_awFront (q₁ := 0) (q₂ := 3) rectP3Cover.open_ α) 1
        (deRhamSecRes sU1xP3 hk0_front 1
          ⟨fromR1P3 k0 c • ExteriorAlgebra.ι _ (KaehlerDifferential.D K _ (tP3 k0)),
            Submodule.smul_mem _ _ (by simp)⟩)).1 =
      secRes sU1xP3 hk0 (fromR1P3 k0 c) •
        ExteriorAlgebra.ι _ (KaehlerDifferential.D K _ (secRes sU1xP3 hk0 (tP3 k0))) := by
    rw [← LinearMap.comp_apply, deRhamSecRes_comp]
    change deRhamAlgMap (secRes sU1xP3 hk0) _ = _
    rw [deRhamAlgMap_smul, deRhamAlgMap_ι, kaehlerMap_D]
  rw [hres1, hres2, smul_mul_assoc, mul_smul_comm, smul_smul, ← mul_smul_comm]; rfl

end FptGysinBindP3

end

theorem solution : FptGysinBindP3.GysinBindP3Cup43Bundle where
  P_mul_detA_homog := HodgeComputer.FourPlusTwoResidual.Proof.gysinBindP3_aux_cup43.P_mul_detA_homog
  cechCup_10_33_eq_zero_of_ne := HodgeComputer.FourPlusTwoResidual.Proof.gysinBindP3_aux_cup43.cechCup_10_33_eq_zero_of_ne
  artClassU1xP3_cup_43 := fun S c e α _ => FptGysinBindP3.artClassU1xP3_cup_43 S c e α
