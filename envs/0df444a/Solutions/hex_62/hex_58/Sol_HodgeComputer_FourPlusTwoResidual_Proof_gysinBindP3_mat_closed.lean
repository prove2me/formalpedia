-- Prove2me | solution 1 for HodgeComputer.FourPlusTwoResidual.Proof.gysinBindP3_mat_closed
-- status  : ACCEPTED   (prove)
-- author  : @benediamond
-- created : 2026-12-02T18:51:03.732344+00:00
-- url     : https://prove2.me/submissions/a91f2889-56d5-4880-a607-a74aaf764ec9

import Definitions.hex_cd.hex_a3.Def_HodgeComputerFPT_GysinBindP3_Matrix
import Theorems.hex_4d.hex_86.Thm_HodgeComputer_FourPlusTwoResidual_Proof_gysinBindP3_euler_diff
import Theorems.hex_a0.hex_93.Thm_HodgeComputer_FourPlusTwoResidual_Proof_gysinBindP3_mat_alg

set_option autoImplicit false

noncomputable section

open CategoryTheory AlgebraicGeometry Limits TopologicalSpace
open HodgeComputer.CechDeRham FptCech FptNormContactSeed FptNormContactMap FptGysinClass FptGysinBindAlg FptGysinBindChart
open scoped TensorProduct

namespace FptGysinBindP3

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

private lemma omegaP3_P3_chart_change (k ℓ : Fin 4) {W : P3_K.Opens} (hk : W ≤ p3Open k) (hℓ : W ≤ p3Open ℓ) :
    deRhamSecRes sP3 hℓ 3 (omegaP3_P3 ℓ) =
      (secRes sP3 hℓ (p3ChartSecEquiv ℓ (p3CoordAlg ℓ k)) ^ 4) • deRhamSecRes sP3 hk 3 (omegaP3_P3 k) :=
  HodgeComputer.FourPlusTwoResidual.Proof.gysinBindP3_euler_diff.{0}.omegaP3_P3_chart_change k ℓ hk hℓ
private lemma omegaP3Rect_chart_change (k ℓ : Fin 4) {W : U1_x_P3.Opens} (hk : W ≤ rectP3 k) (hℓ : W ≤ rectP3 ℓ) :
    deRhamSecRes sU1xP3 hℓ 3 (omegaP3Rect ℓ) =
      (secRes sU1xP3 hℓ (coordP3 ℓ k) ^ 4) • deRhamSecRes sU1xP3 hk 3 (omegaP3Rect k) :=
  HodgeComputer.FourPlusTwoResidual.Proof.gysinBindP3_euler_diff.{0}.omegaP3Rect_chart_change k ℓ hk hℓ
private lemma deRhamPullback_idPiU1_omegaP3Rect (k : Fin 4) :
    deRhamMap (secPullback idPiU1_comp_sU1xP3 (le_of_eq (idPiU1_preimage_rectP3 k).symm)) 3 (omegaP3Rect k) =
      -((3 * (uRect k) ^ 2) • omegaTK3Rect k) :=
  HodgeComputer.FourPlusTwoResidual.Proof.gysinBindP3_euler_diff.{0}.deRhamPullback_idPiU1_omegaP3Rect k _
private lemma dtMulOmegaP3_res (k : Fin 4) {W V : U1_x_P3.Opens} (hW : W ≤ rectP3 k) (hVW : V ≤ W) (c : Sec sU1xP3 W) :
    deRhamSecRes sU1xP3 hVW 4 (dtMulOmegaP3 k hW c) = dtMulOmegaP3 k (hVW.trans hW) (secRes sU1xP3 hVW c) :=
  HodgeComputer.FourPlusTwoResidual.Proof.gysinBindP3_euler_diff.{0}.dtMulOmegaP3_res k hW hVW c
private lemma dtMulOmegaP3_chart_change (k ℓ : Fin 4) {W : U1_x_P3.Opens} (hk : W ≤ rectP3 k) (hℓ : W ≤ rectP3 ℓ) (c : Sec sU1xP3 W) :
    dtMulOmegaP3 ℓ hℓ c = dtMulOmegaP3 k hk (c * secRes sU1xP3 hℓ (coordP3 ℓ k) ^ 4) :=
  HodgeComputer.FourPlusTwoResidual.Proof.gysinBindP3_euler_diff.{0}.dtMulOmegaP3_chart_change k ℓ hk hℓ c
private lemma dtMulOmegaP3_zero (k : Fin 4) {W : U1_x_P3.Opens} (hW : W ≤ rectP3 k) : dtMulOmegaP3 k hW 0 = 0 :=
  HodgeComputer.FourPlusTwoResidual.Proof.gysinBindP3_euler_diff.{0}.dtMulOmegaP3_zero k hW
private lemma dtMulOmegaP3_add (k : Fin 4) {W : U1_x_P3.Opens} (hW : W ≤ rectP3 k) (c₁ c₂ : Sec sU1xP3 W) :
    dtMulOmegaP3 k hW (c₁ + c₂) = dtMulOmegaP3 k hW c₁ + dtMulOmegaP3 k hW c₂ :=
  HodgeComputer.FourPlusTwoResidual.Proof.gysinBindP3_euler_diff.{0}.dtMulOmegaP3_add k hW c₁ c₂
private lemma dtMulOmegaP3_zsmul (k : Fin 4) {W : U1_x_P3.Opens} (hW : W ≤ rectP3 k) (n : ℤ) (c : Sec sU1xP3 W) :
    dtMulOmegaP3 k hW (n • c) = n • dtMulOmegaP3 k hW c :=
  HodgeComputer.FourPlusTwoResidual.Proof.gysinBindP3_euler_diff.{0}.dtMulOmegaP3_zsmul k hW n c
private lemma dtMulOmegaP3_sum {ι : Type*} (s : Finset ι) (k : Fin 4) {W : U1_x_P3.Opens} (hW : W ≤ rectP3 k) (c : ι → Sec sU1xP3 W) :
    dtMulOmegaP3 k hW (∑ i ∈ s, c i) = ∑ i ∈ s, dtMulOmegaP3 k hW (c i) :=
  HodgeComputer.FourPlusTwoResidual.Proof.gysinBindP3_euler_diff.dtMulOmegaP3_sum s k hW c
private lemma p3ChartRing_mem_adjoin (k : Fin 4) (x : P3ChartRing k) :
    x ∈ Algebra.adjoin K (Set.range (p3CoordAlg k)) :=
  HodgeComputer.FourPlusTwoResidual.Proof.gysinBindP3_euler_diff.{0}.p3ChartRing_mem_adjoin k x
private lemma totDiff_dtMulOmegaP3_of_isLocalization (k : Fin 4) {W : U1_x_P3.Opens} (hW : W ≤ rectP3 k)
    (g : Sec sU1xP3 (rectP3 k))
    (hloc : letI : Algebra (Sec sU1xP3 (rectP3 k)) (Sec sU1xP3 W) := (secRes sU1xP3 hW).toRingHom.toAlgebra;
      IsLocalization.Away g (Sec sU1xP3 W)) (c : Sec sU1xP3 W) :
    deRhamTotalDiff K (Sec sU1xP3 W) (dtMulOmegaP3 k hW c).1 = 0 :=
  HodgeComputer.FourPlusTwoResidual.Proof.gysinBindP3_euler_diff.{0}.totDiff_dtMulOmegaP3_of_isLocalization k hW g hloc c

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

private lemma cechDiff_eq_zero_of_apply_eq_zero_P3 {X : Scheme.{0}} {sX : X ⟶ SpecK}
    {m : ℕ} {V : Fin m → X.Opens} {p q : ℕ} {c : cechObj sX V p q}
    (hc : ∀ α, c α = 0) (α : Fin (q + 2) → Fin m) :
    cechDiff sX V p q c α = 0 := by
  change ∑ i : Fin (q + 2), (-1 : ℤ) ^ i.1 •
    deRhamSecRes sX (opensInter_le_face V α i) p (c (α ∘ i.succAbove)) = 0
  exact Finset.sum_eq_zero fun i _ => by rw [hc, map_zero, smul_zero]

namespace ArtSysR1

theorem matCocycle32_closed (S : ArtSysR1) (P : MvPolynomial (Fin 4) R1)
    (hP : P.IsHomogeneous ((∑ j : Fin 4, S.d j) - 4)) :
    (cechDeRhamBicomplex sU1xP3 S.cov32).totD 7 (S.matCocycle32 P) = 0 := by
  funext p q hpq
  have hpq' : p + q = 8 := hpq.down
  by_cases h53 : p = 5 ∧ q = 3
  · rcases h53 with ⟨rfl, rfl⟩
    funext α
    have h0c : cechDiff sU1xP3 S.cov32.open_ 5 2 (S.matCocycle32 P 5 2 ⟨rfl⟩) α = 0 :=
      cechDiff_eq_zero_of_apply_eq_zero_P3 (S.matCocycle32_apply_eq_zero_of_ne P ⟨rfl⟩ (by decide)) α
    change deRhamDiff K (Sec sU1xP3 (opensInter S.cov32.open_ α)) 4 (S.matCocycle32 P 4 3 ⟨rfl⟩ α) +
      (-1 : ℤ) ^ (5 : ℕ) • cechDiff sU1xP3 S.cov32.open_ 5 2 (S.matCocycle32 P 5 2 ⟨rfl⟩) α = 0
    rw [h0c, smul_zero, add_zero]
    apply Subtype.ext
    change deRhamTotalDiff K _ _ = 0
    unfold matCocycle32
    rw [dif_pos ⟨rfl, rfl⟩]; dsimp only
    obtain ⟨g, hloc⟩ := S.cov32_opensInter_isLocalization α
    exact totDiff_dtMulOmegaP3_of_isLocalization (e32.symm (α 0)).2 _ g hloc _
  · by_cases h44 : p = 4 ∧ q = 4
    · rcases h44 with ⟨rfl, rfl⟩
      funext α
      have h0 : S.matCocycle32 P 3 4 ⟨rfl⟩ α = 0 :=
        S.matCocycle32_apply_eq_zero_of_ne P ⟨rfl⟩ (by decide) α
      change deRhamDiff K (Sec sU1xP3 (opensInter S.cov32.open_ α)) 3 (S.matCocycle32 P 3 4 ⟨rfl⟩ α) +
        (-1 : ℤ) ^ (4 : ℕ) • cechDiff sU1xP3 S.cov32.open_ 4 3 (S.matCocycle32 P 4 3 ⟨rfl⟩) α = 0
      rw [h0, map_zero, zero_add, show (-1 : ℤ) ^ (4 : ℕ) = 1 by decide, one_zsmul]
      let k0 := (e32.symm (α 0)).2
      let W := opensInter S.cov32.open_ α
      have hk0 : W ≤ rectP3 k0 := (opensInter_le S.cov32.open_ α 0).trans (S.open32_le_rectP3 _)
      let res := secRes sU1xP3 hk0
      let a : Fin 5 → Fin 8 := fun m => (e32.symm (α m)).1
      have hu5 : ∀ m : Fin 5, IsUnit (res (dehomP3 k0 (S.g8 (a m)))) := fun m =>
        S.isUnit_g8_on_inter hk0 (opensInter_le S.cov32.open_ α m)
      have hface : ∀ i : Fin 5,
          deRhamSecRes sU1xP3 (opensInter_le_face S.cov32.open_ α i) 4
            (S.matCocycle32 P 4 3 ⟨rfl⟩ (α ∘ i.succAbove)) =
          dtMulOmegaP3 k0 hk0 (S.matScalar P k0 hk0 (a ∘ i.succAbove)) := by
        intro i
        unfold matCocycle32
        rw [dif_pos ⟨rfl, rfl⟩]; dsimp only
        rw [dtMulOmegaP3_res]
        dsimp only [Function.comp_apply]
        let ki := (e32.symm (α (i.succAbove 0))).2
        let Wi := opensInter S.cov32.open_ (α ∘ i.succAbove)
        have hWi : Wi ≤ rectP3 ki :=
          (opensInter_le S.cov32.open_ (α ∘ i.succAbove) 0).trans (S.open32_le_rectP3 _)
        have hki : W ≤ rectP3 ki := (opensInter_le_face S.cov32.open_ α i).trans hWi
        have hui : ∀ r : Fin 4, IsUnit (secRes sU1xP3 hWi (dehomP3 ki (S.g8 (a (i.succAbove r))))) :=
          fun r => S.isUnit_g8_on_inter hWi (opensInter_le S.cov32.open_ (α ∘ i.succAbove) r)
        rw [S.matScalar_res P ki hWi (opensInter_le_face S.cov32.open_ α i) _ hui,
          S.dtMulOmegaP3_matScalar_chart_change P hP k0 ki hk0 hki]
        rfl
      change ∑ i : Fin 5, (-1 : ℤ) ^ i.1 •
          deRhamSecRes sU1xP3 (opensInter_le_face S.cov32.open_ α i) 4
            (S.matCocycle32 P 4 3 ⟨rfl⟩ (α ∘ i.succAbove)) = 0
      simp_rw [hface, ← dtMulOmegaP3_zsmul]
      rw [← dtMulOmegaP3_sum, ← dtMulOmegaP3_zero k0 hk0]
      congr 1
      -- Clear the common denominator `∏ m : Fin 5, res (dehomP3 k0 (S.g8 (a m)))`!
      have hprod_unit : IsUnit (∏ m : Fin 5, res (dehomP3 k0 (S.g8 (a m)))) :=
        Finset.prod_induction _ (fun x => IsUnit x) (fun _ _ ha hb => ha.mul hb) isUnit_one
          (fun m _ => hu5 m)
      apply hprod_unit.mul_left_cancel
      rw [mul_zero, Finset.mul_sum]
      have hterm : ∀ i : Fin 5,
          (∏ m : Fin 5, res (dehomP3 k0 (S.g8 (a m)))) *
              ((-1 : ℤ) ^ i.1 • S.matScalar P k0 hk0 (a ∘ i.succAbove)) =
            res (dehomP3 k0 P) *
              ((-1 : Sec sU1xP3 W) ^ i.1 * res (dehomP3 k0 (S.g8 (a i))) *
                Matrix.det (Matrix.of fun r c : Fin 4 => res (dehomP3 k0 (S.Q8 (a (i.succAbove r)) c)))) := by
        intro i
        rw [S.matScalar_eq_of_isUnit P k0 hk0 (a ∘ i.succAbove) (fun r => hu5 (i.succAbove r))]
        have hsplit : (∏ m : Fin 5, res (dehomP3 k0 (S.g8 (a m)))) =
            res (dehomP3 k0 (S.g8 (a i))) * ∏ r : Fin 4, res (dehomP3 k0 (S.g8 (a (i.succAbove r)))) :=
          Fin.prod_univ_succAbove (fun m => res (dehomP3 k0 (S.g8 (a m)))) i
        have hcancel : (∏ r : Fin 4, res (dehomP3 k0 (S.g8 (a (i.succAbove r))))) *
            (∏ r : Fin 4, (hu5 (i.succAbove r)).unit⁻¹.1) = 1 := by
          rw [← Finset.prod_mul_distrib]
          exact Finset.prod_eq_one fun r _ => (hu5 (i.succAbove r)).mul_val_inv
        have hdet : res (dehomP3 k0 (S.detQ8 (a ∘ i.succAbove))) =
            Matrix.det (Matrix.of fun r c : Fin 4 => res (dehomP3 k0 (S.Q8 (a (i.succAbove r)) c))) := by
          unfold detQ8
          change (res.toRingHom.comp (dehomP3 k0))
            (Matrix.det (Matrix.of fun r c : Fin 4 => S.Q8 ((a ∘ i.succAbove) r) c)) = _
          rw [RingHom.map_det]
          congr 1
        have hsign : ∀ x : Sec sU1xP3 W, (-1 : ℤ) ^ i.1 • x = (-1 : Sec sU1xP3 W) ^ i.1 * x := fun x => by
          rw [zsmul_eq_mul, Int.cast_pow, Int.cast_neg, Int.cast_one]
        rw [hsign, map_mul, map_mul, hdet, hsplit]
        calc res (dehomP3 k0 (S.g8 (a i))) * (∏ r : Fin 4, res (dehomP3 k0 (S.g8 (a (i.succAbove r))))) *
              ((-1 : Sec sU1xP3 W) ^ i.1 *
                (res (dehomP3 k0 P) *
                  Matrix.det (Matrix.of fun r c : Fin 4 => res (dehomP3 k0 (S.Q8 (a (i.succAbove r)) c))) *
                  ∏ r : Fin 4, (hu5 (i.succAbove r)).unit⁻¹.1))
            = res (dehomP3 k0 P) *
                ((-1 : Sec sU1xP3 W) ^ i.1 * res (dehomP3 k0 (S.g8 (a i))) *
                  Matrix.det (Matrix.of fun r c : Fin 4 => res (dehomP3 k0 (S.Q8 (a (i.succAbove r)) c)))) *
                ((∏ r : Fin 4, res (dehomP3 k0 (S.g8 (a (i.succAbove r))))) *
                  ∏ r : Fin 4, (hu5 (i.succAbove r)).unit⁻¹.1) := by ring
          _ = _ := by rw [hcancel, mul_one]
      simp_rw [hterm, ← Finset.mul_sum]
      have hlap := laplace_col0_comb_eq_zero
        (fun m : Fin 5 => res (dehomP3 k0 (S.g8 (a m))))
        (fun m c => res (dehomP3 k0 (S.Q8 (a m) c)))
        (fun c => res (dehomP3 k0 (S.f c)))
        (fun m => by
          have h := congrArg (fun x => res (dehomP3 k0 x)) (S.g8_eq_sum (a m))
          simpa only [map_sum, map_mul] using h)
      rw [hlap, mul_zero]
    · cases p with
      | zero =>
        cases q with
        | zero => omega
        | succ q' =>
          funext α
          have h0c : cechDiff sU1xP3 S.cov32.open_ 0 q' (S.matCocycle32 P 0 q' ⟨by omega⟩) α = 0 :=
            cechDiff_eq_zero_of_apply_eq_zero_P3 (S.matCocycle32_apply_eq_zero_of_ne P ⟨by omega⟩ (by omega)) α
          change (0 : deRhamModule K (Sec sU1xP3 (opensInter S.cov32.open_ α)) 0) +
            (-1 : ℤ) ^ (0 : ℕ) • cechDiff sU1xP3 S.cov32.open_ 0 q' (S.matCocycle32 P 0 q' ⟨by omega⟩) α = 0
          rw [h0c, smul_zero, add_zero]
      | succ p' =>
        cases q with
        | zero =>
          funext α
          have h0 : S.matCocycle32 P p' 0 ⟨by omega⟩ α = 0 :=
            S.matCocycle32_apply_eq_zero_of_ne P ⟨by omega⟩ (by omega) α
          change deRhamDiff K (Sec sU1xP3 (opensInter S.cov32.open_ α)) p' (S.matCocycle32 P p' 0 ⟨by omega⟩ α) + 0 = 0
          rw [h0, map_zero, add_zero]
        | succ q' =>
          funext α
          have h1 : ¬ (p' = 4 ∧ q' + 1 = 3) := fun h => h53 ⟨by omega, h.2⟩
          have h2 : ¬ (p' + 1 = 4 ∧ q' = 3) := fun h => h44 ⟨h.1, by omega⟩
          have hb1 : S.matCocycle32 P p' (q' + 1) ⟨by omega⟩ α = 0 :=
            S.matCocycle32_apply_eq_zero_of_ne P ⟨by omega⟩ h1 α
          have hb2c : cechDiff sU1xP3 S.cov32.open_ (p' + 1) q' (S.matCocycle32 P (p' + 1) q' ⟨by omega⟩) α = 0 :=
            cechDiff_eq_zero_of_apply_eq_zero_P3 (S.matCocycle32_apply_eq_zero_of_ne P ⟨by omega⟩ h2) α
          change deRhamDiff K (Sec sU1xP3 (opensInter S.cov32.open_ α)) p' (S.matCocycle32 P p' (q' + 1) ⟨by omega⟩ α) +
            (-1 : ℤ) ^ (p' + 1) • cechDiff sU1xP3 S.cov32.open_ (p' + 1) q' (S.matCocycle32 P (p' + 1) q' ⟨by omega⟩) α = 0
          rw [hb1, hb2c, map_zero, smul_zero, add_zero]

lemma artCocycle16P3_closed (S : ArtSysR1) (P : MvPolynomial (Fin 4) R1)
    (hP : P.IsHomogeneous ((∑ j : Fin 4, S.d j) - 4)) :
    (cechDeRhamBicomplex sU1xP3 S.covArt16P3).totD 7 (S.artCocycle16P3 P) = 0 := by
  let x : (cechDeRhamComplex sU1xP3 S.cov32).obj (Int.ofNat 7) := S.matCocycle32 P
  have hcomm := LinearMap.congr_fun
    ((refinementMap sU1xP3 S.cov32 S.covArt16P3 ρArt S.hρArt).comm (Int.ofNat 7)) x
  have hzero : (cechDeRhamComplex sU1xP3 S.cov32).d (Int.ofNat 7) x = 0 :=
    S.matCocycle32_closed P hP
  change ((cechDeRhamComplex sU1xP3 S.covArt16P3).d (Int.ofNat 7) ∘ₗ
    (refinementMap sU1xP3 S.cov32 S.covArt16P3 ρArt S.hρArt).f (Int.ofNat 7)) x = 0
  rw [hcomm, LinearMap.comp_apply, hzero, map_zero]

lemma stdCocycle4P3_closed (S : ArtSysR1) (P : MvPolynomial (Fin 4) R1)
    (hP : P.IsHomogeneous ((∑ j : Fin 4, S.d j) - 4)) :
    (cechDeRhamBicomplex sU1xP3 rectP3Cover).totD 7 (S.stdCocycle4P3 P) = 0 := by
  let x : (cechDeRhamComplex sU1xP3 S.cov32).obj (Int.ofNat 7) := S.matCocycle32 P
  have hcomm := LinearMap.congr_fun
    ((refinementMap sU1xP3 S.cov32 rectP3Cover ρStd S.hρStd).comm (Int.ofNat 7)) x
  have hzero : (cechDeRhamComplex sU1xP3 S.cov32).d (Int.ofNat 7) x = 0 :=
    S.matCocycle32_closed P hP
  change ((cechDeRhamComplex sU1xP3 rectP3Cover).d (Int.ofNat 7) ∘ₗ
    (refinementMap sU1xP3 S.cov32 rectP3Cover ρStd S.hρStd).f (Int.ofNat 7)) x = 0
  rw [hcomm, LinearMap.comp_apply, hzero, map_zero]

lemma artCocycle16P3_apply_43 (S : ArtSysR1) (P : MvPolynomial (Fin 4) R1)
    (hP : P.IsHomogeneous ((∑ j : Fin 4, S.d j) - 4)) (α : Fin 4 → Fin 16) :
    let k0 := (e16.symm (α 0)).2
    let W := opensInter S.covArt16P3.open_ α
    let hk0 : W ≤ rectP3 k0 := (opensInter_le S.covArt16P3.open_ α 0).trans (S.open32_le_rectP3 _)
    S.artCocycle16P3 P 4 3 ⟨rfl⟩ α =
      dtMulOmegaP3 k0 hk0
        (S.matScalar P k0 hk0 fun r => (e16.symm (α r)).1.natAdd 4) := by
  intro k0 W hk0
  have href := refinementMap_apply sU1xP3 S.cov32 S.covArt16P3 ρArt S.hρArt 7 4 3 ⟨rfl⟩
    (S.matCocycle32 P) α
  let W' := opensInter S.cov32.open_ (ρArt ∘ α)
  let k' := (e32.symm ((ρArt ∘ α) 0)).2
  have hk' : W' ≤ rectP3 k' := (opensInter_le S.cov32.open_ (ρArt ∘ α) 0).trans (S.open32_le_rectP3 _)
  have hW_le' : W ≤ W' := le_iInf fun m => (opensInter_le S.covArt16P3.open_ α m).trans (S.hρArt (α m))
  have hm43 : S.matCocycle32 P 4 3 ⟨rfl⟩ (ρArt ∘ α) =
      dtMulOmegaP3 k' hk' (S.matScalar P k' hk' fun r => (e32.symm ((ρArt ∘ α) r)).1) := by
    unfold matCocycle32; rw [dif_pos ⟨rfl, rfl⟩]
  refine href.trans ?_
  change deRhamSecRes sU1xP3 hW_le' 4 (S.matCocycle32 P 4 3 ⟨rfl⟩ (ρArt ∘ α)) = _
  rw [hm43, dtMulOmegaP3_res]
  have hui : ∀ r : Fin 4, IsUnit (secRes sU1xP3 hk' (dehomP3 k' (S.g8 (e32.symm ((ρArt ∘ α) r)).1))) :=
    fun r => S.isUnit_g8_on_inter hk' (opensInter_le S.cov32.open_ (ρArt ∘ α) r)
  rw [S.matScalar_res P k' hk' hW_le' _ hui,
    S.dtMulOmegaP3_matScalar_chart_change P hP k0 k' hk0 (hW_le'.trans hk')]
  have he : ∀ r : Fin 4, (e32.symm ((ρArt ∘ α) r)).1 = (e16.symm (α r)).1.natAdd 4 := fun r => by
    simp only [Function.comp_apply, ρArt, Equiv.symm_apply_apply]
  simp only [he]

/-- Explicit evaluation of `stdCocycle4P3` at `(4, 3)` on any `α : Fin 4 → Fin 4`. -/
lemma stdCocycle4P3_apply_43 (S : ArtSysR1) (P : MvPolynomial (Fin 4) R1)
    (hP : P.IsHomogeneous ((∑ j : Fin 4, S.d j) - 4)) (α : Fin 4 → Fin 4) :
    let k0 := α 0
    let W := opensInter rectP3Cover.open_ α
    let hk0 : W ≤ rectP3 k0 := opensInter_le rectP3Cover.open_ α 0
    S.stdCocycle4P3 P 4 3 ⟨rfl⟩ α =
      dtMulOmegaP3 k0 hk0 (S.matScalar P k0 hk0 fun r => (α r).castAdd 4) := by
  intro k0 W hk0
  have href := refinementMap_apply sU1xP3 S.cov32 rectP3Cover ρStd S.hρStd 7 4 3 ⟨rfl⟩
    (S.matCocycle32 P) α
  let W' := opensInter S.cov32.open_ (ρStd ∘ α)
  let k' := (e32.symm ((ρStd ∘ α) 0)).2
  have hk' : W' ≤ rectP3 k' := (opensInter_le S.cov32.open_ (ρStd ∘ α) 0).trans (S.open32_le_rectP3 _)
  have hW_le' : W ≤ W' := le_iInf fun m => (opensInter_le rectP3Cover.open_ α m).trans (S.hρStd (α m))
  have hm43 : S.matCocycle32 P 4 3 ⟨rfl⟩ (ρStd ∘ α) =
      dtMulOmegaP3 k' hk' (S.matScalar P k' hk' fun r => (e32.symm ((ρStd ∘ α) r)).1) := by
    unfold matCocycle32; rw [dif_pos ⟨rfl, rfl⟩]
  refine href.trans ?_
  change deRhamSecRes sU1xP3 hW_le' 4 (S.matCocycle32 P 4 3 ⟨rfl⟩ (ρStd ∘ α)) = _
  rw [hm43, dtMulOmegaP3_res]
  have hui : ∀ r : Fin 4, IsUnit (secRes sU1xP3 hk' (dehomP3 k' (S.g8 (e32.symm ((ρStd ∘ α) r)).1))) :=
    fun r => S.isUnit_g8_on_inter hk' (opensInter_le S.cov32.open_ (ρStd ∘ α) r)
  rw [S.matScalar_res P k' hk' hW_le' _ hui,
    S.dtMulOmegaP3_matScalar_chart_change P hP k0 k' hk0 (hW_le'.trans hk')]
  have he : ∀ r : Fin 4, (e32.symm ((ρStd ∘ α) r)).1 = (α r).castAdd 4 := fun r => by
    simp only [Function.comp_apply, ρStd, Equiv.symm_apply_apply]
  simp only [he]

end ArtSysR1

end FptGysinBindP3

end

theorem solution : FptGysinBindP3.GysinBindP3MatClosedBundle where
  matCocycle32_closed := FptGysinBindP3.ArtSysR1.matCocycle32_closed
  artCocycle16P3_closed := FptGysinBindP3.ArtSysR1.artCocycle16P3_closed
  stdCocycle4P3_closed := FptGysinBindP3.ArtSysR1.stdCocycle4P3_closed
  artCocycle16P3_apply_43 := FptGysinBindP3.ArtSysR1.artCocycle16P3_apply_43
  stdCocycle4P3_apply_43 := FptGysinBindP3.ArtSysR1.stdCocycle4P3_apply_43
