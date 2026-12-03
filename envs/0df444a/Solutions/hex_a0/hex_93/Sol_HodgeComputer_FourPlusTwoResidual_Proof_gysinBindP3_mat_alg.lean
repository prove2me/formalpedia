-- Prove2me | solution 1 for HodgeComputer.FourPlusTwoResidual.Proof.gysinBindP3_mat_alg
-- status  : ACCEPTED   (prove)
-- author  : @benediamond
-- created : 2026-12-02T18:49:57.406674+00:00
-- url     : https://prove2.me/submissions/8f11b95f-d374-41f1-88d9-d7d7a0ffe8ff

import Definitions.hex_cd.hex_a3.Def_HodgeComputerFPT_GysinBindP3_Matrix
import Theorems.hex_4d.hex_86.Thm_HodgeComputer_FourPlusTwoResidual_Proof_gysinBindP3_euler_diff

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

lemma permDetR_id (R : Type*) [CommRing R] : permDetR R id = 1 := by
  rw [permDetR]
  have h1 : Matrix.of (fun r c : Fin 4 => if (id : Fin 4 → Fin 4) r = c then (1 : R) else 0) =
      (1 : Matrix (Fin 4) (Fin 4) R) := by
    ext r c; simp [Matrix.one_apply]
  rw [h1, Matrix.det_one]

lemma permDetR_map {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) (α : Fin 4 → Fin 4) :
    φ (permDetR R α) = permDetR S α := by
  rw [permDetR, permDetR, RingHom.map_det]
  congr 1; ext r c
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply]
  split_ifs <;> simp

lemma permDetR_map_algHom {R S : Type*} [CommRing R] [CommRing S] [Algebra K R] [Algebra K S]
    (φ : R →ₐ[K] S) (α : Fin 4 → Fin 4) :
    φ (permDetR R α) = permDetR S α :=
  permDetR_map φ.toRingHom α

lemma permDetR_eq_zero_of_not_injective {R : Type*} [CommRing R] {α : Fin 4 → Fin 4}
    (hα : ¬ Function.Injective α) : permDetR R α = 0 := by
  unfold Function.Injective at hα
  push Not at hα
  obtain ⟨r₁, r₂, heq, hne⟩ := hα
  exact Matrix.det_zero_of_row_eq hne (funext fun k => by simp [heq])

lemma permDetR_of_perm {R : Type*} [CommRing R] (σ : Equiv.Perm (Fin 4)) :
    permDetR R σ = (Equiv.Perm.sign σ : R) := by
  rw [permDetR, ← Matrix.det_transpose, Matrix.det_apply']
  rw [Finset.sum_eq_single σ]
  · simp
  · intro τ _ hτ
    have hex : ∃ r : Fin 4, σ r ≠ τ r := by
      by_contra hall; push Not at hall; exact hτ (Equiv.ext fun r => (hall r).symm)
    obtain ⟨r, hr⟩ := hex
    have hprod : ∏ i : Fin 4, (if σ i = τ i then (1 : R) else 0) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ r) (by simp [hr])
    change (Equiv.Perm.sign τ : R) * (∏ i : Fin 4, (if σ i = τ i then (1 : R) else 0)) = 0
    rw [hprod, mul_zero]
  · intro hnot; exact (hnot (Finset.mem_univ σ)).elim

lemma det_submatrix_row_eq_permDetR_mul_det {R : Type*} [CommRing R]
    (M : Matrix (Fin 4) (Fin 4) R) (α : Fin 4 → Fin 4) :
    Matrix.det (Matrix.of fun r c : Fin 4 => M (α r) c) = permDetR R α * M.det := by
  let P : Matrix (Fin 4) (Fin 4) R := Matrix.of fun r k => if α r = k then (1 : R) else 0
  have hmul : Matrix.of (fun r c : Fin 4 => M (α r) c) = P * M := by
    ext r c
    simp only [Matrix.of_apply, Matrix.mul_apply, P, ite_mul, one_mul, zero_mul,
      Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  rw [hmul, Matrix.det_mul]; rfl

private lemma alt4_perm_P3 {n : ℕ} {M : Type*} [AddCommGroup M]
    (F : Fin n → Fin n → Fin n → Fin n → M) (i j k l : Fin n) (τ : Equiv.Perm (Fin 4)) :
    let v := ![i, j, k, l] ∘ τ
    alt4 F (v 0) (v 1) (v 2) (v 3) = (Equiv.Perm.sign τ : ℤ) • alt4 F i j k l := by
  intro v
  unfold alt4
  rw [Finset.smul_sum]
  refine Fintype.sum_equiv (Equiv.mulLeft τ) _ _ fun σ => ?_
  have hv : ![v 0, v 1, v 2, v 3] ∘ σ = ![i, j, k, l] ∘ (τ * σ) := by
    funext a
    simp only [Function.comp_apply, Equiv.Perm.mul_apply]
    generalize σ a = b
    fin_cases b <;> rfl
  change (if (![v 0, v 1, v 2, v 3] ∘ σ) 0 < (![v 0, v 1, v 2, v 3] ∘ σ) 1 ∧
        (![v 0, v 1, v 2, v 3] ∘ σ) 1 < (![v 0, v 1, v 2, v 3] ∘ σ) 2 ∧
        (![v 0, v 1, v 2, v 3] ∘ σ) 2 < (![v 0, v 1, v 2, v 3] ∘ σ) 3 then
      (Equiv.Perm.sign σ : ℤ) • F ((![v 0, v 1, v 2, v 3] ∘ σ) 0) ((![v 0, v 1, v 2, v 3] ∘ σ) 1)
        ((![v 0, v 1, v 2, v 3] ∘ σ) 2) ((![v 0, v 1, v 2, v 3] ∘ σ) 3)
      else 0) =
    (Equiv.Perm.sign τ : ℤ) •
      (if (![i, j, k, l] ∘ (τ * σ)) 0 < (![i, j, k, l] ∘ (τ * σ)) 1 ∧
        (![i, j, k, l] ∘ (τ * σ)) 1 < (![i, j, k, l] ∘ (τ * σ)) 2 ∧
        (![i, j, k, l] ∘ (τ * σ)) 2 < (![i, j, k, l] ∘ (τ * σ)) 3 then
      (Equiv.Perm.sign (τ * σ) : ℤ) • F ((![i, j, k, l] ∘ (τ * σ)) 0) ((![i, j, k, l] ∘ (τ * σ)) 1)
        ((![i, j, k, l] ∘ (τ * σ)) 2) ((![i, j, k, l] ∘ (τ * σ)) 3)
      else 0)
  rw [hv]
  split_ifs
  · rw [map_mul, Units.val_mul, ← mul_zsmul]
    have hsq : (Equiv.Perm.sign τ : ℤ) * (Equiv.Perm.sign τ : ℤ) = 1 := by
      rcases Int.units_eq_one_or (Equiv.Perm.sign τ) with h | h <;> simp [h]
    rw [← mul_assoc, hsq, one_mul]
  · rw [smul_zero]

lemma bridge6_art_eq_zero_of_not_injective {A : Type*} [CommRing A]
    (f : Fin 6 → A) (q5 wu : A) {j : Fin 4 → Fin 4} (hj : ¬ Function.Injective j) :
    bridge6 f q5 wu (artIdx (j 0)) (artIdx (j 1)) (artIdx (j 2)) (artIdx (j 3)) = 0 := by
  unfold Function.Injective at hj
  push Not at hj
  obtain ⟨r₁, r₂, heq, hne⟩ := hj
  apply alt4_eq_zero_of_eq
  have h1 : artIdx (j r₁) = artIdx (j r₂) := congrArg artIdx heq
  fin_cases r₁ <;> fin_cases r₂ <;> first | exact absurd rfl hne | simp_all

lemma bridge6_art_of_injective {A : Type*} [CommRing A]
    (f : Fin 6 → A) (q5 wu : A) {j : Fin 4 → Fin 4} (hj : Function.Injective j)
    (u0 : IsUnit (f 0)) (u1 : IsUnit (f 1)) (u4 : IsUnit (f 4)) (u5 : IsUnit q5) :
    bridge6 f q5 wu (artIdx (j 0)) (artIdx (j 1)) (artIdx (j 2)) (artIdx (j 3)) =
      permDetR A j * (f 3 * u0.unit⁻¹.1 * u1.unit⁻¹.1 * u4.unit⁻¹.1 * u5.unit⁻¹.1) := by
  let σ : Equiv.Perm (Fin 4) := Equiv.ofBijective j (Finite.injective_iff_bijective.mp hj)
  have hσ_eq : ∀ r : Fin 4, σ r = j r := fun _ => rfl
  have hperm := alt4_perm_P3 (bridge6Ord f q5 wu) (artIdx 0) (artIdx 1) (artIdx 2) (artIdx 3) σ
  have hv : ∀ r : Fin 4, (![artIdx 0, artIdx 1, artIdx 2, artIdx 3] ∘ σ) r = artIdx (j r) := fun r => by
    change ![artIdx 0, artIdx 1, artIdx 2, artIdx 3] (j r) = artIdx (j r)
    generalize j r = b; fin_cases b <;> rfl
  simp only [hv] at hperm
  change alt4 (bridge6Ord f q5 wu) (artIdx (j 0)) (artIdx (j 1)) (artIdx (j 2)) (artIdx (j 3)) = _
  rw [hperm]
  have h0123 : alt4 (bridge6Ord f q5 wu) (artIdx 0) (artIdx 1) (artIdx 2) (artIdx 3) =
      f 3 * u0.unit⁻¹.1 * u1.unit⁻¹.1 * u4.unit⁻¹.1 * u5.unit⁻¹.1 :=
    bridge6_0154 f q5 wu u0 u1 u4 u5
  rw [h0123]
  have hpdet : permDetR A j = (Equiv.Perm.sign σ : A) := by
    have hjeq : j = (σ : Fin 4 → Fin 4) := funext fun r => (hσ_eq r).symm
    rw [hjeq, permDetR_of_perm]
  rw [hpdet, zsmul_eq_mul]

/-- 5×5 Laplace-expansion vanishing identity: if column 0 is a linear combination of columns `1..4`,
then `∑_{m : Fin 5} (-1)^m * g m * det (Q ∘ m.succAbove) = 0`! -/
lemma laplace_col0_comb_eq_zero {R : Type*} [CommRing R]
    (g : Fin 5 → R) (Q : Fin 5 → Fin 4 → R) (c : Fin 4 → R)
    (hcomb : ∀ r : Fin 5, g r = ∑ k : Fin 4, Q r k * c k) :
    ∑ m : Fin 5, (-1 : R) ^ m.1 * g m *
      Matrix.det (Matrix.of fun r k : Fin 4 => Q (m.succAbove r) k) = 0 := by
  let M : Matrix (Fin 5) (Fin 5) R :=
    Matrix.of fun r j => Fin.cases (g r) (fun k => Q r k) j
  have hlap : M.det = ∑ m : Fin 5, (-1 : R) ^ m.1 * g m *
      Matrix.det (Matrix.of fun r k : Fin 4 => Q (m.succAbove r) k) := by
    rw [Matrix.det_succ_column_zero M]
    refine Finset.sum_congr rfl fun m _ => ?_
    have hsub : M.submatrix m.succAbove Fin.succ = Matrix.of fun r k : Fin 4 => Q (m.succAbove r) k := by
      ext r k; rfl
    rw [hsub]
    simp only [M, Matrix.of_apply, Fin.cases_zero, mul_assoc]
  rw [← hlap]
  let col : Fin 4 → Fin 5 → R := fun k r => M r k.succ
  have hcol0 : M = M.updateCol 0 (∑ k : Fin 4, c k • col k) := by
    ext r j
    refine Fin.cases ?_ ?_ j
    · simp only [Matrix.updateCol_self, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, col, M,
        Matrix.of_apply, Fin.cases_zero, Fin.cases_succ, hcomb r]
      refine Finset.sum_congr rfl fun k _ => mul_comm _ _
    · intro k; simp
  rw [hcol0]
  have hdet_sum : ∀ s : Finset (Fin 4),
      (M.updateCol 0 (∑ k ∈ s, c k • col k)).det =
        ∑ k ∈ s, c k * (M.updateCol 0 (col k)).det := by
    intro s; classical
    induction s using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty]
      exact Matrix.det_eq_zero_of_column_eq_zero 0 (fun r => by simp)
    | @insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, Matrix.det_updateCol_add,
        Matrix.det_updateCol_smul, ih]
  rw [hdet_sum]
  refine Finset.sum_eq_zero fun k _ => ?_
  have hzero : (M.updateCol 0 (col k)).det = 0 :=
    Matrix.det_zero_of_column_eq (Fin.succ_ne_zero k).symm (fun r => by simp [col])
  rw [hzero, mul_zero]

private lemma cechDiff_eq_zero_of_apply_eq_zero_P3 {X : Scheme.{0}} {sX : X ⟶ SpecK}
    {m : ℕ} {V : Fin m → X.Opens} {p q : ℕ} {c : cechObj sX V p q}
    (hc : ∀ α, c α = 0) (α : Fin (q + 2) → Fin m) :
    cechDiff sX V p q c α = 0 := by
  change ∑ i : Fin (q + 2), (-1 : ℤ) ^ i.1 •
    deRhamSecRes sX (opensInter_le_face V α i) p (c (α ∘ i.succAbove)) = 0
  exact Finset.sum_eq_zero fun i _ => by rw [hc, map_zero, smul_zero]

lemma p3Open_inf_eq_basicOpen (k ℓ : Fin 4) :
    p3Open ℓ ⊓ p3Open k =
      P3_K.basicOpen (secToΓ sP3 (p3Open k) (p3ChartSecEquiv k (p3CoordAlg k ℓ))) := by
  let ιk := Proj.awayι P3Grad (MvPolynomial.X k) (x_mem_P3Grad' k) Nat.zero_lt_one
  have hrk : ιk.opensRange = p3Open k := Proj.opensRange_awayι P3Grad _ (x_mem_P3Grad' k) Nat.zero_lt_one
  have hle : ⊤ ≤ ιk ⁻¹ᵁ p3Open k := by rw [← hrk]; exact ιk.preimage_opensRange.ge
  have helem : HomogeneousLocalization.Away.isLocalizationElem
      (x_mem_P3Grad' k) (x_mem_P3Grad' ℓ) = p3CoordAlg k ℓ := by
    apply HomogeneousLocalization.val_injective
    simp only [HomogeneousLocalization.Away.isLocalizationElem, p3CoordAlg,
      HomogeneousLocalization.Away.mk, HomogeneousLocalization.val_mk, pow_one]
  have hpre_LHS : ιk ⁻¹ᵁ (p3Open ℓ ⊓ p3Open k) = PrimeSpectrum.basicOpen (p3CoordAlg k ℓ) := by
    rw [Scheme.Hom.preimage_inf, eq_top_iff.mpr hle, inf_top_eq, ← helem]
    exact Proj.awayι_preimage_basicOpen P3Grad (x_mem_P3Grad' k) Nat.zero_lt_one
      (x_mem_P3Grad' ℓ) Nat.zero_lt_one
  have hpre_RHS : ιk ⁻¹ᵁ P3_K.basicOpen (secToΓ sP3 (p3Open k) (p3ChartSecEquiv k (p3CoordAlg k ℓ))) =
      PrimeSpectrum.basicOpen (p3CoordAlg k ℓ) := by
    rw [Scheme.preimage_basicOpen]
    have hres_top := Scheme.basicOpen_res (Spec (CommRingCat.of (P3ChartRing k)))
      ((ιk.app (p3Open k)).hom (secToΓ sP3 (p3Open k) (p3ChartSecEquiv k (p3CoordAlg k ℓ))))
      (homOfLE hle).op
    rw [top_inf_eq] at hres_top
    rw [← hres_top]
    change (Spec (CommRingCat.of (P3ChartRing k))).basicOpen
      ((ιk.appLE (p3Open k) ⊤ hle).hom (p3ChartSecEquiv k (p3CoordAlg k ℓ))) = _
    rw [basicOpen_eq_of_affine']
    have hinv : (Scheme.ΓSpecIso (CommRingCat.of (P3ChartRing k))).hom
        ((ιk.appLE (p3Open k) ⊤ hle).hom (p3ChartSecEquiv k (p3CoordAlg k ℓ))) =
        p3CoordAlg k ℓ :=
      (p3ChartSecEquiv k).symm_apply_apply (p3CoordAlg k ℓ)
    rw [hinv]
  have hpre_eq : ιk ⁻¹ᵁ (p3Open ℓ ⊓ p3Open k) =
      ιk ⁻¹ᵁ P3_K.basicOpen (secToΓ sP3 (p3Open k) (p3ChartSecEquiv k (p3CoordAlg k ℓ))) :=
    hpre_LHS.trans hpre_RHS.symm
  apply Opens.ext; ext p; constructor
  · intro hp
    obtain ⟨q, hqp⟩ := hrk.symm ▸ hp.2
    have hq : q ∈ ιk ⁻¹ᵁ (p3Open ℓ ⊓ p3Open k) := by
      rw [Scheme.Hom.mem_preimage, hqp]; exact hp
    rw [hpre_eq, Scheme.Hom.mem_preimage, hqp] at hq
    exact hq
  · intro hp
    obtain ⟨q, hqp⟩ := hrk.symm ▸ P3_K.basicOpen_le _ hp
    have hq : q ∈ ιk ⁻¹ᵁ P3_K.basicOpen (secToΓ sP3 (p3Open k) (p3ChartSecEquiv k (p3CoordAlg k ℓ))) := by
      rw [Scheme.Hom.mem_preimage, hqp]; exact hp
    rw [← hpre_eq, Scheme.Hom.mem_preimage, hqp] at hq
    exact hq

namespace ArtSysR1

lemma d8_castAdd (S : ArtSysR1) (i : Fin 4) : S.d8 (i.castAdd 4) = S.N := by
  unfold d8; simp [i.2]

lemma d8_natAdd (S : ArtSysR1) (j : Fin 4) : S.d8 (j.natAdd 4) = S.d j := by
  unfold d8
  have hnot : ¬ (j.natAdd 4).1 < 4 := by simp
  simp only [hnot, ↓reduceDIte]
  congr 1; ext; simp

lemma Q8_castAdd (S : ArtSysR1) (i j : Fin 4) : S.Q8 (i.castAdd 4) j = S.A i j := by
  unfold Q8; simp [i.2]

lemma Q8_natAdd (S : ArtSysR1) (i j : Fin 4) :
    S.Q8 (i.natAdd 4) j = if i = j then 1 else 0 := by
  unfold Q8
  have hnot : ¬ (i.natAdd 4).1 < 4 := by simp
  simp only [hnot, ↓reduceDIte]
  have heq : (⟨(i.natAdd 4).1 - 4, by omega⟩ : Fin 4) = i := by ext; simp
  rw [heq]

lemma g8_homog (S : ArtSysR1) (a : Fin 8) : (S.g8 a).IsHomogeneous (S.d8 a) := by
  unfold g8 d8
  split_ifs with h
  · have h1 := (MvPolynomial.isHomogeneous_X R1 (⟨a.1, h⟩ : Fin 4)).pow S.N
    rwa [one_mul] at h1
  · exact S.hf ⟨a.1 - 4, by omega⟩

lemma g8_eq_sum (S : ArtSysR1) (a : Fin 8) : S.g8 a = ∑ j : Fin 4, S.Q8 a j * S.f j := by
  unfold g8 Q8
  split_ifs with h
  · exact S.hA ⟨a.1, h⟩
  · simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]

lemma detQ8_natAdd (S : ArtSysR1) (j : Fin 4 → Fin 4) :
    S.detQ8 (fun r => (j r).natAdd 4) = permDetR (MvPolynomial (Fin 4) R1) j := by
  unfold detQ8 permDetR
  congr 1; apply Matrix.ext; intro r c
  exact S.Q8_natAdd (j r) c

lemma detQ8_castAdd (S : ArtSysR1) (i : Fin 4 → Fin 4) :
    S.detQ8 (fun r => (i r).castAdd 4) = permDetR (MvPolynomial (Fin 4) R1) i * S.A.det := by
  unfold detQ8
  have hm : Matrix.of (fun r c : Fin 4 => S.Q8 ((i r).castAdd 4) c) =
      Matrix.of (fun r c : Fin 4 => S.A (i r) c) := by
    apply Matrix.ext; intro r c; exact S.Q8_castAdd (i r) c
  rw [hm, det_submatrix_row_eq_permDetR_mul_det]

/-- Exact homogeneity and degree non-underflow of `P * S.detQ8 a`! -/
lemma P_mul_detQ8_homog (S : ArtSysR1) (P : MvPolynomial (Fin 4) R1)
    (hP : P.IsHomogeneous ((∑ j : Fin 4, S.d j) - 4)) (a : Fin 4 → Fin 8) :
    (P * S.detQ8 a).IsHomogeneous ((∑ r : Fin 4, S.d8 (a r)) - 4) ∧
      (P * S.detQ8 a = 0 ∨ 4 ≤ ∑ r : Fin 4, S.d8 (a r)) := by
  have hterm : ∀ σ : Equiv.Perm (Fin 4),
      (P * ∏ r : Fin 4, S.Q8 (a r) (σ r)).IsHomogeneous ((∑ r : Fin 4, S.d8 (a r)) - 4) ∧
        (P * ∏ r : Fin 4, S.Q8 (a r) (σ r) = 0 ∨ 4 ≤ ∑ r : Fin 4, S.d8 (a r)) := by
    intro σ
    by_cases hok : ∀ r : Fin 4, (a r).1 < 4 ∨ (⟨(a r).1 - 4, by omega⟩ : Fin 4) = σ r
    · have hle : ∀ r : Fin 4, S.d (σ r) ≤ S.d8 (a r) := fun r => by
        unfold d8
        rcases hok r with hlt | heq
        · simp only [hlt, ↓reduceDIte]; exact S.hdN (σ r)
        · split_ifs with hlt
          · exact S.hdN (σ r)
          · rw [heq]
      have hQh : ∀ r : Fin 4, (S.Q8 (a r) (σ r)).IsHomogeneous (S.d8 (a r) - S.d (σ r)) := fun r => by
        unfold Q8 d8
        rcases hok r with hlt | heq
        · simp only [hlt, ↓reduceDIte]; exact S.hA_homog ⟨(a r).1, hlt⟩ (σ r)
        · split_ifs with hlt
          · exact S.hA_homog ⟨(a r).1, hlt⟩ (σ r)
          · simp only [heq, Nat.sub_self]
            exact MvPolynomial.isHomogeneous_one (Fin 4) R1
      have hprod_hom : (∏ r : Fin 4, S.Q8 (a r) (σ r)).IsHomogeneous
          (∑ r : Fin 4, (S.d8 (a r) - S.d (σ r))) :=
        MvPolynomial.IsHomogeneous.prod Finset.univ _ _ fun r _ => hQh r
      have hsum_d : ∑ r : Fin 4, S.d (σ r) = ∑ j : Fin 4, S.d j := Equiv.sum_comp σ S.d
      have hsum_le : ∑ r : Fin 4, S.d (σ r) ≤ ∑ r : Fin 4, S.d8 (a r) :=
        Finset.sum_le_sum fun r _ => hle r
      have hsum_sub : ∑ r : Fin 4, (S.d8 (a r) - S.d (σ r)) =
          (∑ r : Fin 4, S.d8 (a r)) - ∑ r : Fin 4, S.d (σ r) := by
        have hadd : (∑ r : Fin 4, (S.d8 (a r) - S.d (σ r))) + ∑ r : Fin 4, S.d (σ r) =
            ∑ r : Fin 4, S.d8 (a r) := by
          rw [← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun r _ => Nat.sub_add_cancel (hle r)
        omega
      have hge4 : 4 ≤ ∑ r : Fin 4, S.d8 (a r) := le_trans S.hsum_ge (hsum_d ▸ hsum_le)
      have hdeg_eq : ((∑ j : Fin 4, S.d j) - 4) + ∑ r : Fin 4, (S.d8 (a r) - S.d (σ r)) =
          (∑ r : Fin 4, S.d8 (a r)) - 4 := by
        have := S.hsum_ge; omega
      refine ⟨?_, Or.inr hge4⟩
      rw [← hdeg_eq]
      exact hP.mul hprod_hom
    · push Not at hok
      obtain ⟨r, hge, hne⟩ := hok
      have h0 : S.Q8 (a r) (σ r) = 0 := by
        unfold Q8
        have hnot : ¬ (a r).1 < 4 := by omega
        simp only [hnot, ↓reduceDIte, hne, ↓reduceIte]
      have hprod0 : P * ∏ r' : Fin 4, S.Q8 (a r') (σ r') = 0 := by
        rw [Finset.prod_eq_zero (Finset.mem_univ r) h0, mul_zero]
      rw [hprod0]
      exact ⟨MvPolynomial.isHomogeneous_zero _ _ _, Or.inl rfl⟩
  have hexp : P * S.detQ8 a =
      ∑ σ : Equiv.Perm (Fin 4), (Equiv.Perm.sign σ : ℤ) • (P * ∏ r : Fin 4, S.Q8 (a r) (σ r)) := by
    rw [detQ8, ← Matrix.det_transpose, Matrix.det_apply', Finset.mul_sum]
    refine Finset.sum_congr rfl fun σ _ => ?_
    change P * ((Equiv.Perm.sign σ : MvPolynomial (Fin 4) R1) * ∏ r : Fin 4, S.Q8 (a r) (σ r)) =
      (Equiv.Perm.sign σ : ℤ) • (P * ∏ r : Fin 4, S.Q8 (a r) (σ r))
    rw [zsmul_eq_mul]; ring
  rw [hexp]
  refine ⟨MvPolynomial.IsHomogeneous.sum _ _ _ fun σ _ => ?_, ?_⟩
  · have hhom := (hterm σ).1
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hs | hs
    · rw [hs]; simpa using hhom
    · rw [hs]; simpa using hhom.neg
  · by_cases h4 : 4 ≤ ∑ r : Fin 4, S.d8 (a r)
    · exact Or.inr h4
    · left
      refine Finset.sum_eq_zero fun σ _ => ?_
      have h0 := (hterm σ).2.resolve_right h4
      rw [h0, smul_zero]

lemma isUnit_g8_on_open32 (S : ArtSysR1) (ak : Fin 8 × Fin 4) :
    IsUnit (secRes sU1xP3 (S.open32_le_rectP3 ak) (dehomP3 ak.2 (S.g8 ak.1))) := by
  have hu := RingedSpace.isUnit_res_basicOpen U1_x_P3.toRingedSpace
    (secToΓ sU1xP3 (rectP3 ak.2) (dehomP3 ak.2 (S.g8 ak.1)))
  exact hu

lemma isUnit_g8_on_inter (S : ArtSysR1) {k0 : Fin 4} {ak : Fin 8 × Fin 4} {W : U1_x_P3.Opens}
    (hk0 : W ≤ rectP3 k0) (hak : W ≤ S.open32 ak) :
    IsUnit (secRes sU1xP3 hk0 (dehomP3 k0 (S.g8 ak.1))) := by
  have hWℓ : W ≤ rectP3 ak.2 := hak.trans (S.open32_le_rectP3 ak)
  have huℓ : IsUnit (secRes sU1xP3 hWℓ (dehomP3 ak.2 (S.g8 ak.1))) := by
    have h1 := AlgHom.congr_fun (secRes_comp sU1xP3 hak (S.open32_le_rectP3 ak))
      (dehomP3 ak.2 (S.g8 ak.1))
    rw [← h1]
    exact (S.isUnit_g8_on_open32 ak).map (secRes sU1xP3 hak).toRingHom
  rw [dehomP3_homog_trans k0 ak.2 hk0 hWℓ (S.g8_homog ak.1)] at huℓ
  exact (IsUnit.mul_iff.mp huℓ).2

lemma open32_inf_rectP3_eq_basicOpen (S : ArtSysR1) (a : Fin 8) (ℓ k : Fin 4) :
    ∃ g : Sec sU1xP3 (rectP3 k),
      S.open32 (a, ℓ) ⊓ rectP3 k = U1_x_P3.basicOpen (secToΓ sU1xP3 (rectP3 k) g) := by
  let g1 : Sec sU1xP3 (rectP3 k) := coordP3 k ℓ
  let g2 : Sec sU1xP3 (rectP3 k) := dehomP3 k (S.g8 a)
  refine ⟨g1 * g2, ?_⟩
  rw [map_mul, Scheme.basicOpen_mul]
  have hrect : rectP3 ℓ ⊓ rectP3 k = U1_x_P3.basicOpen (secToΓ sU1xP3 (rectP3 k) g1) := by
    have hpre := congrArg (prodDataU1xP3.π₂ ⁻¹ᵁ ·) (p3Open_inf_eq_basicOpen k ℓ)
    rw [Scheme.Hom.preimage_inf, ← rectP3_eq_preimage ℓ, ← rectP3_eq_preimage k,
      Scheme.preimage_basicOpen] at hpre
    have hres_g1 := Scheme.basicOpen_res U1_x_P3
      ((prodDataU1xP3.π₂.app (p3Open k)).hom (secToΓ sP3 (p3Open k) (p3ChartSecEquiv k (p3CoordAlg k ℓ))))
      (homOfLE (prodRect_le_snd prodDataU1xP3.π₁ prodDataU1xP3.π₂ ⊤ (p3Open k))).op
    have hle_bo : U1_x_P3.basicOpen
        ((prodDataU1xP3.π₂.app (p3Open k)).hom (secToΓ sP3 (p3Open k) (p3ChartSecEquiv k (p3CoordAlg k ℓ)))) ≤
        prodRect prodDataU1xP3.π₁ prodDataU1xP3.π₂ ⊤ (p3Open k) := by
      change _ ≤ rectP3 k
      rw [rectP3_eq_preimage k]
      exact U1_x_P3.basicOpen_le _
    rw [inf_eq_right.mpr hle_bo] at hres_g1
    exact hpre.trans hres_g1.symm
  let W := rectP3 ℓ ⊓ rectP3 k
  have hWk : W ≤ rectP3 k := inf_le_right
  have hWℓ : W ≤ rectP3 ℓ := inf_le_left
  have hres_ℓ : S.open32 (a, ℓ) ⊓ rectP3 k =
      U1_x_P3.basicOpen (secToΓ sU1xP3 W (secRes sU1xP3 hWℓ (dehomP3 ℓ (S.g8 a)))) := by
    have h1 := (Scheme.basicOpen_res U1_x_P3 (secToΓ sU1xP3 (rectP3 ℓ) (dehomP3 ℓ (S.g8 a)))
      (homOfLE hWℓ).op).symm
    change U1_x_P3.basicOpen (secToΓ sU1xP3 (rectP3 ℓ) (dehomP3 ℓ (S.g8 a))) ⊓ rectP3 k =
      U1_x_P3.basicOpen ((U1_x_P3.presheaf.map (homOfLE hWℓ).op).hom
        (secToΓ sU1xP3 (rectP3 ℓ) (dehomP3 ℓ (S.g8 a))))
    rw [← h1]
    apply Opens.ext; ext x; constructor
    · rintro ⟨hx1, hx2⟩; exact ⟨⟨S.open32_le_rectP3 (a, ℓ) hx1, hx2⟩, hx1⟩
    · rintro ⟨⟨_, hx2⟩, hx1⟩; exact ⟨hx1, hx2⟩
  have hres_k : U1_x_P3.basicOpen (secToΓ sU1xP3 (rectP3 k) g1) ⊓
      U1_x_P3.basicOpen (secToΓ sU1xP3 (rectP3 k) g2) =
      U1_x_P3.basicOpen (secToΓ sU1xP3 W (secRes sU1xP3 hWk g2)) := by
    rw [← hrect]
    exact (Scheme.basicOpen_res U1_x_P3 (secToΓ sU1xP3 (rectP3 k) g2) (homOfLE hWk).op).symm
  rw [hres_ℓ, hres_k, dehomP3_homog_trans k ℓ hWk hWℓ (S.g8_homog a)]
  obtain ⟨hL_inv, _⟩ := coordP3_overlap k ℓ hWk hWℓ
  have hL_unit : IsUnit (secRes sU1xP3 hWℓ (coordP3 ℓ k)) :=
    ⟨⟨secRes sU1xP3 hWℓ (coordP3 ℓ k), secRes sU1xP3 hWk (coordP3 k ℓ), hL_inv, by rwa [mul_comm]⟩, rfl⟩
  have hLpow_unit : IsUnit (secToΓ sU1xP3 W (secRes sU1xP3 hWℓ (coordP3 ℓ k) ^ S.d8 a)) :=
    hL_unit.pow (S.d8 a)
  change U1_x_P3.basicOpen
      (secToΓ sU1xP3 W (secRes sU1xP3 hWℓ (coordP3 ℓ k) ^ S.d8 a) *
        secToΓ sU1xP3 W (secRes sU1xP3 hWk g2)) = _
  rw [Scheme.basicOpen_mul, Scheme.basicOpen_of_isUnit U1_x_P3 hLpow_unit,
    inf_eq_right.mpr (U1_x_P3.basicOpen_le _)]

lemma cov32_opensInter_isLocalization (S : ArtSysR1) {q : ℕ} (α : Fin (q + 1) → Fin 32) :
    let k0 := (e32.symm (α 0)).2
    ∃ g : Sec sU1xP3 (rectP3 k0),
      letI : Algebra (Sec sU1xP3 (rectP3 k0)) (Sec sU1xP3 (opensInter S.cov32.open_ α)) :=
        (secRes sU1xP3 ((opensInter_le S.cov32.open_ α 0).trans (S.open32_le_rectP3 _))).toRingHom.toAlgebra
      IsLocalization.Away g (Sec sU1xP3 (opensInter S.cov32.open_ α)) :=
  isLocalization_away_basicOpen_inter (isAffineOpen_rectP3 (e32.symm (α 0)).2)
    (fun i => S.cov32.open_ (α i))
    (fun i => S.open32_inf_rectP3_eq_basicOpen (e32.symm (α i)).1 (e32.symm (α i)).2 (e32.symm (α 0)).2)
    (S.open32_le_rectP3 (e32.symm (α 0)))

private lemma isUnit_inv_unique {R : Type*} [CommRing R] {x : R} (u₁ u₂ : IsUnit x) :
    u₁.unit⁻¹.1 = u₂.unit⁻¹.1 := by
  have h1 : u₁.unit = u₂.unit := Units.ext (u₁.unit_spec.trans u₂.unit_spec.symm)
  rw [h1]

lemma matScalar_eq_of_isUnit (S : ArtSysR1) (P : MvPolynomial (Fin 4) R1) (k : Fin 4)
    {W : U1_x_P3.Opens} (hW : W ≤ rectP3 k) (a : Fin 4 → Fin 8)
    (hu : ∀ r : Fin 4, IsUnit (secRes sU1xP3 hW (dehomP3 k (S.g8 (a r))))) :
    S.matScalar P k hW a =
      secRes sU1xP3 hW (dehomP3 k (P * S.detQ8 a)) * ∏ r : Fin 4, (hu r).unit⁻¹.1 := by
  unfold matScalar
  exact dif_pos hu

lemma matScalar_res (S : ArtSysR1) (P : MvPolynomial (Fin 4) R1) (k : Fin 4)
    {W V : U1_x_P3.Opens} (hW : W ≤ rectP3 k) (hVW : V ≤ W) (a : Fin 4 → Fin 8)
    (hu : ∀ r : Fin 4, IsUnit (secRes sU1xP3 hW (dehomP3 k (S.g8 (a r))))) :
    secRes sU1xP3 hVW (S.matScalar P k hW a) = S.matScalar P k (hVW.trans hW) a := by
  have hcomp : ∀ x, secRes sU1xP3 hVW (secRes sU1xP3 hW x) = secRes sU1xP3 (hVW.trans hW) x :=
    fun x => AlgHom.congr_fun (secRes_comp sU1xP3 hVW hW) x
  have huV : ∀ r : Fin 4, IsUnit (secRes sU1xP3 (hVW.trans hW) (dehomP3 k (S.g8 (a r)))) := fun r => by
    rw [← hcomp]; exact (hu r).map (secRes sU1xP3 hVW).toRingHom
  rw [S.matScalar_eq_of_isUnit P k hW a hu, S.matScalar_eq_of_isUnit P k (hVW.trans hW) a huV,
    map_mul, map_prod, hcomp]
  congr 1
  refine Finset.prod_congr rfl fun r _ => ?_
  have hmul : secRes sU1xP3 hVW (hu r).unit⁻¹.1 * secRes sU1xP3 (hVW.trans hW) (dehomP3 k (S.g8 (a r))) = 1 := by
    rw [← hcomp, ← map_mul, (hu r).val_inv_mul, map_one]
  exact ((huV r).mul_right_cancel (hmul.trans (huV r).val_inv_mul.symm))

lemma dtMulOmegaP3_matScalar_chart_change (S : ArtSysR1) (P : MvPolynomial (Fin 4) R1)
    (hP : P.IsHomogeneous ((∑ j : Fin 4, S.d j) - 4)) (k ℓ : Fin 4)
    {W : U1_x_P3.Opens} (hk : W ≤ rectP3 k) (hℓ : W ≤ rectP3 ℓ) (a : Fin 4 → Fin 8) :
    dtMulOmegaP3 ℓ hℓ (S.matScalar P ℓ hℓ a) = dtMulOmegaP3 k hk (S.matScalar P k hk a) := by
  rw [dtMulOmegaP3_chart_change k ℓ hk hℓ]
  congr 1
  obtain ⟨hL_inv, _⟩ := coordP3_overlap k ℓ hk hℓ
  set L := secRes sU1xP3 hℓ (coordP3 ℓ k)
  set Linv := secRes sU1xP3 hk (coordP3 k ℓ)
  have hL_unit : IsUnit L := ⟨⟨L, Linv, hL_inv, by rwa [mul_comm]⟩, rfl⟩
  have hLinv_L : Linv * L = 1 := by rwa [mul_comm]
  have hg_tr : ∀ r : Fin 4, secRes sU1xP3 hℓ (dehomP3 ℓ (S.g8 (a r))) =
      L ^ S.d8 (a r) * secRes sU1xP3 hk (dehomP3 k (S.g8 (a r))) := fun r =>
    dehomP3_homog_trans k ℓ hk hℓ (S.g8_homog (a r))
  have hu_iff : (∀ r : Fin 4, IsUnit (secRes sU1xP3 hℓ (dehomP3 ℓ (S.g8 (a r))))) ↔
      (∀ r : Fin 4, IsUnit (secRes sU1xP3 hk (dehomP3 k (S.g8 (a r))))) := by
    constructor
    · intro h r; have hr := h r; rw [hg_tr r] at hr; exact (IsUnit.mul_iff.mp hr).2
    · intro h r; rw [hg_tr r]; exact (hL_unit.pow _).mul (h r)
  by_cases huk : ∀ r : Fin 4, IsUnit (secRes sU1xP3 hk (dehomP3 k (S.g8 (a r))))
  · have huℓ : ∀ r : Fin 4, IsUnit (secRes sU1xP3 hℓ (dehomP3 ℓ (S.g8 (a r)))) := hu_iff.mpr huk
    rw [S.matScalar_eq_of_isUnit P ℓ hℓ a huℓ, S.matScalar_eq_of_isUnit P k hk a huk]
    obtain ⟨hhom, hzero_or⟩ := S.P_mul_detQ8_homog P hP a
    rcases hzero_or with h0 | h4
    · simp [h0]
    · rw [dehomP3_homog_trans k ℓ hk hℓ hhom]
      have hinv_eq : ∀ r : Fin 4, (huℓ r).unit⁻¹.1 = Linv ^ S.d8 (a r) * (huk r).unit⁻¹.1 := fun r => by
        apply (huℓ r).mul_right_cancel
        rw [(huℓ r).val_inv_mul, hg_tr r]
        symm
        calc Linv ^ S.d8 (a r) * (huk r).unit⁻¹.1 *
              (L ^ S.d8 (a r) * secRes sU1xP3 hk (dehomP3 k (S.g8 (a r))))
            = (Linv * L) ^ S.d8 (a r) *
                ((huk r).unit⁻¹.1 * secRes sU1xP3 hk (dehomP3 k (S.g8 (a r)))) := by
              rw [mul_pow]; ring
          _ = 1 := by rw [hLinv_L, one_pow, (huk r).val_inv_mul, mul_one]
      simp_rw [hinv_eq, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
      have hLcancel : L ^ ((∑ r : Fin 4, S.d8 (a r)) - 4) * Linv ^ (∑ r : Fin 4, S.d8 (a r)) * L ^ 4 = 1 := by
        calc L ^ ((∑ r : Fin 4, S.d8 (a r)) - 4) * Linv ^ (∑ r : Fin 4, S.d8 (a r)) * L ^ 4
            = (L ^ ((∑ r : Fin 4, S.d8 (a r)) - 4) * L ^ 4) * Linv ^ (∑ r : Fin 4, S.d8 (a r)) := by ring
          _ = L ^ (∑ r : Fin 4, S.d8 (a r)) * Linv ^ (∑ r : Fin 4, S.d8 (a r)) := by
              rw [← pow_add, Nat.sub_add_cancel h4]
          _ = (L * Linv) ^ (∑ r : Fin 4, S.d8 (a r)) := (mul_pow _ _ _).symm
          _ = 1 := by rw [hL_inv, one_pow]
      linear_combination
        (secRes sU1xP3 hk (dehomP3 k (P * S.detQ8 a)) * ∏ r : Fin 4, (huk r).unit⁻¹.1) * hLcancel
  · have huℓ : ¬ ∀ r : Fin 4, IsUnit (secRes sU1xP3 hℓ (dehomP3 ℓ (S.g8 (a r)))) :=
      fun h => huk (hu_iff.mp h)
    unfold matScalar
    simp only [huℓ, huk, ↓reduceDIte, zero_mul]

lemma matCocycle32_eq_zero_of_ne (S : ArtSysR1) (P : MvPolynomial (Fin 4) R1)
    {p q : ℕ} (hpq : PLift (p + q = 7)) (hne : ¬ (p = 4 ∧ q = 3)) :
    (S.matCocycle32 P p q hpq : cechObj sU1xP3 S.cov32.open_ p q) = 0 := by
  unfold matCocycle32
  exact dite_eq_right_iff.mpr fun h => (hne h).elim

lemma matCocycle32_apply_eq_zero_of_ne (S : ArtSysR1) (P : MvPolynomial (Fin 4) R1)
    {p q : ℕ} (hpq : PLift (p + q = 7)) (hne : ¬ (p = 4 ∧ q = 3))
    (α : Fin (q + 1) → Fin S.cov32.m) :
    S.matCocycle32 P p q hpq α = 0 :=
  congrFun (S.matCocycle32_eq_zero_of_ne P hpq hne) α

end ArtSysR1

end FptGysinBindP3

end

universe u v

theorem solution : FptGysinBindP3.GysinBindP3MatAlgBundle.{u, v} where
  permDetR_id := FptGysinBindP3.permDetR_id
  permDetR_map := FptGysinBindP3.permDetR_map
  permDetR_map_algHom := FptGysinBindP3.permDetR_map_algHom
  permDetR_eq_zero_of_not_injective := FptGysinBindP3.permDetR_eq_zero_of_not_injective
  permDetR_of_perm := FptGysinBindP3.permDetR_of_perm
  det_submatrix_row_eq_permDetR_mul_det := FptGysinBindP3.det_submatrix_row_eq_permDetR_mul_det
  bridge6_art_eq_zero_of_not_injective := FptGysinBindP3.bridge6_art_eq_zero_of_not_injective
  bridge6_art_of_injective := FptGysinBindP3.bridge6_art_of_injective
  laplace_col0_comb_eq_zero := FptGysinBindP3.laplace_col0_comb_eq_zero
  p3Open_inf_eq_basicOpen := FptGysinBindP3.p3Open_inf_eq_basicOpen
  d8_castAdd := FptGysinBindP3.ArtSysR1.d8_castAdd
  d8_natAdd := FptGysinBindP3.ArtSysR1.d8_natAdd
  Q8_castAdd := FptGysinBindP3.ArtSysR1.Q8_castAdd
  Q8_natAdd := FptGysinBindP3.ArtSysR1.Q8_natAdd
  g8_homog := FptGysinBindP3.ArtSysR1.g8_homog
  g8_eq_sum := FptGysinBindP3.ArtSysR1.g8_eq_sum
  detQ8_natAdd := FptGysinBindP3.ArtSysR1.detQ8_natAdd
  detQ8_castAdd := FptGysinBindP3.ArtSysR1.detQ8_castAdd
  P_mul_detQ8_homog := FptGysinBindP3.ArtSysR1.P_mul_detQ8_homog
  isUnit_g8_on_open32 := FptGysinBindP3.ArtSysR1.isUnit_g8_on_open32
  isUnit_g8_on_inter := FptGysinBindP3.ArtSysR1.isUnit_g8_on_inter
  open32_inf_rectP3_eq_basicOpen := FptGysinBindP3.ArtSysR1.open32_inf_rectP3_eq_basicOpen
  cov32_opensInter_isLocalization := FptGysinBindP3.ArtSysR1.cov32_opensInter_isLocalization
  matScalar_eq_of_isUnit := FptGysinBindP3.ArtSysR1.matScalar_eq_of_isUnit
  matScalar_res := FptGysinBindP3.ArtSysR1.matScalar_res
  dtMulOmegaP3_matScalar_chart_change := FptGysinBindP3.ArtSysR1.dtMulOmegaP3_matScalar_chart_change
  matCocycle32_eq_zero_of_ne := FptGysinBindP3.ArtSysR1.matCocycle32_eq_zero_of_ne
  matCocycle32_apply_eq_zero_of_ne := FptGysinBindP3.ArtSysR1.matCocycle32_apply_eq_zero_of_ne
