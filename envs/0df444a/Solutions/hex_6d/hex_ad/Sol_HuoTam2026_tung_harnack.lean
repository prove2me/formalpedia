-- Prove2me | solution 1 for HuoTam2026.tung_harnack
-- status  : ACCEPTED   (prove)
-- author  : @amenyxia
-- created : 2026-12-18T04:46:59.499854+00:00
-- url     : https://prove2.me/submissions/db5d9920-19aa-4c88-bdbe-b75bb8ef6360

import Definitions.hex_5c.hex_8d.Def_HuoTam2026_Defs
import Mathlib

open Matrix
open scoped ComplexOrder
open HuoTam2026

private lemma unitary_conj_det {n : Type*} [Fintype n] [DecidableEq n]
    (U : unitaryGroup n ℂ) (M : Matrix n n ℂ) :
    det ((U : Matrix n n ℂ) * M * star (U : Matrix n n ℂ)) = det M := by
  rw [det_mul, det_mul, mul_right_comm, ← det_mul]
  have hU : (U : Matrix n n ℂ) * star (U : Matrix n n ℂ) = 1 := Unitary.coe_mul_star_self U
  rw [hU, det_one, one_mul]

private lemma unitary_conj_mul {n : Type*} [Fintype n] [DecidableEq n]
    (U : unitaryGroup n ℂ) (X Y : Matrix n n ℂ) :
    ((U : Matrix n n ℂ) * X * star (U : Matrix n n ℂ)) *
      ((U : Matrix n n ℂ) * Y * star (U : Matrix n n ℂ)) =
      (U : Matrix n n ℂ) * (X * Y) * star (U : Matrix n n ℂ) := by
  calc ((U : Matrix n n ℂ) * X * star (U : Matrix n n ℂ)) *
        ((U : Matrix n n ℂ) * Y * star (U : Matrix n n ℂ))
      = (U : Matrix n n ℂ) * X * (star (U : Matrix n n ℂ) * (U : Matrix n n ℂ)) *
          Y * star (U : Matrix n n ℂ) := by simp only [mul_assoc]
    _ = (U : Matrix n n ℂ) * X * 1 * Y * star (U : Matrix n n ℂ) := by
        rw [Unitary.coe_star_mul_self]
    _ = (U : Matrix n n ℂ) * (X * Y) * star (U : Matrix n n ℂ) := by
        simp only [mul_one, mul_assoc]

private lemma phi_eq_sum_harnackF_eigenvalues {n : Type*} [Fintype n] [DecidableEq n]
    {X : Matrix n n ℂ} (hX_psd : X.PosSemidef) :
    Phi X = ∑ k, harnackF (hX_psd.isHermitian.eigenvalues k) := by
  let hX := hX_psd.isHermitian
  let U := hX.eigenvectorUnitary
  let lam := hX.eigenvalues
  have hlam_nn : ∀ k, 0 ≤ lam k := hX_psd.eigenvalues_nonneg
  have hX_spec : X = (U : Matrix n n ℂ) * diagonal (fun k => (lam k : ℂ)) * star (U : Matrix n n ℂ) := by
    simpa [U, Unitary.conjStarAlgAut_apply, Function.comp_def] using hX.spectral_theorem
  have hX2 : Xᴴ * X = (U : Matrix n n ℂ) * diagonal (fun k => ((lam k ^ 2 : ℝ) : ℂ)) * star (U : Matrix n n ℂ) := by
    conv_lhs => lhs; rw [hX.eq]
    rw [hX_spec, unitary_conj_mul, diagonal_mul_diagonal]
    congr 2; ext k; push_cast; ring
  have hcp : (Xᴴ * X).charpoly = ∏ k, (Polynomial.X - Polynomial.C ((lam k ^ 2 : ℝ) : ℂ)) := by
    rw [hX2, charpoly_mul_comm, ← mul_assoc]
    have hU : star (U : Matrix n n ℂ) * (U : Matrix n n ℂ) = 1 := Unitary.coe_star_mul_self U
    rw [hU, one_mul, charpoly_diagonal]
  have hroots : (Xᴴ * X).charpoly.roots =
      Multiset.map (fun k => ((lam k ^ 2 : ℝ) : ℂ)) Finset.univ.val := by
    rw [hcp, Polynomial.roots_prod _ _ (Finset.prod_ne_zero_iff.mpr fun a _ =>
      Polynomial.X_sub_C_ne_zero _)]
    simp only [Polynomial.roots_X_sub_C, Multiset.bind_singleton]
  have hroots2 := (isHermitian_conjTranspose_mul_self X).roots_charpoly_eq_eigenvalues
  have heq_ms : Multiset.map (fun k => ((lam k ^ 2 : ℝ) : ℂ)) Finset.univ.val =
      Multiset.map (RCLike.ofReal ∘ (isHermitian_conjTranspose_mul_self X).eigenvalues) Finset.univ.val :=
    hroots.symm.trans hroots2
  have hsum := congrArg (fun ms : Multiset ℂ => (ms.map (fun z => harnackF (Real.sqrt z.re))).sum) heq_ms
  simp only [Multiset.map_map, Function.comp_def, Complex.ofReal_re] at hsum
  change (∑ k, harnackF (Real.sqrt (lam k ^ 2))) = ∑ k, harnackF (singVal X k) at hsum
  rw [Phi, ← hsum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Real.sqrt_sq (hlam_nn k)]

private lemma hermitian_eigenvalues_lt_one {n : Type*} [Fintype n] [DecidableEq n]
    {X : Matrix n n ℂ} (hX_herm : X.IsHermitian) (hX : IsStrictContraction X) :
    ∀ k, hX_herm.eigenvalues k ^ 2 < 1 := by
  let U := hX_herm.eigenvectorUnitary
  let lam := hX_herm.eigenvalues
  have hX_spec : X = (U : Matrix n n ℂ) * diagonal (fun k => (lam k : ℂ)) * star (U : Matrix n n ℂ) := by
    simpa [U, Unitary.conjStarAlgAut_apply, Function.comp_def] using hX_herm.spectral_theorem
  have hX2 : Xᴴ * X = (U : Matrix n n ℂ) * diagonal (fun k => ((lam k ^ 2 : ℝ) : ℂ)) * star (U : Matrix n n ℂ) := by
    conv_lhs => lhs; rw [hX_herm.eq]
    rw [hX_spec, unitary_conj_mul, diagonal_mul_diagonal]
    congr 2; ext k; push_cast; ring
  have hdiag : diagonal (fun k => ((1 - lam k ^ 2 : ℝ) : ℂ)) =
      (U : Matrix n n ℂ)ᴴ * (1 - Xᴴ * X) * (U : Matrix n n ℂ) := by
    have hU : star (U : Matrix n n ℂ) * (U : Matrix n n ℂ) = 1 := Unitary.coe_star_mul_self U
    have hU_eq : (U : Matrix n n ℂ)ᴴ = star (U : Matrix n n ℂ) := rfl
    rw [hU_eq, mul_sub, sub_mul, mul_one, hU, hX2]
    have hmul : star (U : Matrix n n ℂ) *
        ((U : Matrix n n ℂ) * diagonal (fun k => ((lam k ^ 2 : ℝ) : ℂ)) * star (U : Matrix n n ℂ)) *
        (U : Matrix n n ℂ) = diagonal (fun k => ((lam k ^ 2 : ℝ) : ℂ)) := by
      calc star (U : Matrix n n ℂ) *
            ((U : Matrix n n ℂ) * diagonal (fun k => ((lam k ^ 2 : ℝ) : ℂ)) * star (U : Matrix n n ℂ)) *
            (U : Matrix n n ℂ)
          = (star (U : Matrix n n ℂ) * (U : Matrix n n ℂ)) *
              diagonal (fun k => ((lam k ^ 2 : ℝ) : ℂ)) * (star (U : Matrix n n ℂ) * (U : Matrix n n ℂ)) := by
              simp only [mul_assoc]
        _ = diagonal (fun k => ((lam k ^ 2 : ℝ) : ℂ)) := by rw [hU, one_mul, mul_one]
    rw [hmul, ← diagonal_one, diagonal_sub]
    congr 1; ext k; simp
  have hU_unit : IsUnit (U : Matrix n n ℂ) :=
    ⟨⟨U, star U, Unitary.coe_mul_star_self U, Unitary.coe_star_mul_self U⟩, rfl⟩
  have hdiag_pd : (diagonal (fun k => ((1 - lam k ^ 2 : ℝ) : ℂ))).PosDef := by
    rw [hdiag]
    have hstar : (U : Matrix n n ℂ)ᴴ = star (U : Matrix n n ℂ) := rfl
    rw [hstar]
    exact hU_unit.posDef_star_left_conjugate_iff (x := 1 - Xᴴ * X) |>.mpr hX
  intro k
  have hk := posDef_diagonal_iff.mp hdiag_pd k
  rw [Complex.zero_lt_real] at hk
  linarith

private lemma posSemidef_harnackQuot_eq {n : Type*} [Fintype n] [DecidableEq n]
    {X : Matrix n n ℂ} (hX_psd : X.PosSemidef) (hX : IsStrictContraction X) :
    harnackQuot X = Real.exp (Phi X) := by
  let hX_herm := hX_psd.isHermitian
  let U := hX_herm.eigenvectorUnitary
  let μ := hX_herm.eigenvalues
  have hμ_nn : ∀ k, 0 ≤ μ k := hX_psd.eigenvalues_nonneg
  have hμ_sq : ∀ k, μ k ^ 2 < 1 := hermitian_eigenvalues_lt_one hX_herm hX
  have hμ_lt : ∀ k, μ k < 1 := fun k => by nlinarith [hμ_nn k, hμ_sq k]
  have hX_spec : X = (U : Matrix n n ℂ) * diagonal (fun k => (μ k : ℂ)) * star (U : Matrix n n ℂ) := by
    simpa [U, Unitary.conjStarAlgAut_apply, Function.comp_def] using hX_herm.spectral_theorem
  have hX2 : Xᴴ * X = (U : Matrix n n ℂ) * diagonal (fun k => ((μ k ^ 2 : ℝ) : ℂ)) * star (U : Matrix n n ℂ) := by
    conv_lhs => lhs; rw [hX_herm.eq]
    rw [hX_spec, unitary_conj_mul, diagonal_mul_diagonal]
    congr 2; ext k; push_cast; ring
  have h1X2 : 1 - Xᴴ * X = (U : Matrix n n ℂ) * diagonal (fun k => ((1 - μ k ^ 2 : ℝ) : ℂ)) * star (U : Matrix n n ℂ) := by
    have h1_eq : (1 : Matrix n n ℂ) = (U : Matrix n n ℂ) * 1 * star (U : Matrix n n ℂ) := by
      rw [mul_one]; exact (Unitary.coe_mul_star_self U).symm
    conv_lhs => rw [h1_eq, hX2]
    rw [← sub_mul, ← mul_sub]
    congr 2
    rw [← diagonal_one, diagonal_sub]
    congr 1; ext k; simp
  have hdet_num : (det (1 - Xᴴ * X)).re = ∏ k, (1 - μ k ^ 2) := by
    rw [h1X2, unitary_conj_det, det_diagonal, ← Complex.ofReal_prod, Complex.ofReal_re]
  have h1X : 1 - X = (U : Matrix n n ℂ) * diagonal (fun k => ((1 - μ k : ℝ) : ℂ)) * star (U : Matrix n n ℂ) := by
    have h1_eq : (1 : Matrix n n ℂ) = (U : Matrix n n ℂ) * 1 * star (U : Matrix n n ℂ) := by
      rw [mul_one]; exact (Unitary.coe_mul_star_self U).symm
    conv_lhs => rw [h1_eq, hX_spec]
    rw [← sub_mul, ← mul_sub]
    congr 2
    rw [← diagonal_one, diagonal_sub]
    congr 1; ext k; simp
  have hdet_1X : det (1 - X) = ((∏ k, (1 - μ k) : ℝ) : ℂ) := by
    rw [h1X, unitary_conj_det, det_diagonal]; push_cast; rfl
  have hns_1X : Complex.normSq (det (1 - X)) = ∏ k, (1 - μ k) ^ 2 := by
    rw [hdet_1X, Complex.normSq_ofReal, ← sq, Finset.prod_pow]
  dsimp [harnackQuot]
  rw [hdet_num, hns_1X, phi_eq_sum_harnackF_eigenvalues hX_psd, Real.exp_sum, ← Finset.prod_div_distrib]
  refine Finset.prod_congr rfl fun k _ => ?_
  have hp : 0 < 1 + μ k := by linarith [hμ_nn k]
  have hm : 0 < 1 - μ k := by linarith [hμ_lt k]
  rw [harnackF, Real.exp_log (div_pos hp hm)]
  field_simp [hp.ne', hm.ne']
  ring

private lemma mul_eq_mul_of_ge {a b c d : ℝ} (hc : 0 < c) (hd : 0 < d)
    (hac : c ≤ a) (hbd : d ≤ b) (heq : a * b = c * d) : a = c ∧ b = d := by
  exact ⟨le_antisymm (by nlinarith) hac, le_antisymm (by nlinarith) hbd⟩

private lemma mul_eq_mul_of_le {a b c d : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hac : a ≤ c) (hbd : b ≤ d) (heq : a * b = c * d) : a = c ∧ b = d := by
  exact ⟨le_antisymm hac (by nlinarith), le_antisymm hbd (by nlinarith)⟩

private lemma real_eq_neg_one_of_sq_eq {σ x nsq : ℝ} (hσ : 0 < σ) (hns : nsq ≤ 1)
    (hx : -1 ≤ x) (heq : (1 + σ) ^ 2 = 1 - 2 * σ * x + σ ^ 2 * nsq) :
    x = -1 := by
  have hle : 2 * σ ≤ -2 * σ * x := by nlinarith [sq_nonneg σ]
  have hle2 : x ≤ -1 := by nlinarith
  linarith

private lemma neg_posSemidef_harnackQuot_eq {n : Type*} [Fintype n] [DecidableEq n]
    {X : Matrix n n ℂ} (hneg_psd : (-X).PosSemidef) (hX : IsStrictContraction X) :
    harnackQuot X = Real.exp (-Phi X) := by
  set Y : Matrix n n ℂ := -X
  let hY_herm := hneg_psd.isHermitian
  let U := hY_herm.eigenvectorUnitary
  let ν := hY_herm.eigenvalues
  have hν_nn : ∀ k, 0 ≤ ν k := hneg_psd.eigenvalues_nonneg
  have hY_contr : IsStrictContraction Y := by
    dsimp [IsStrictContraction] at hX ⊢
    dsimp [Y]
    simpa [conjTranspose_neg, neg_mul, mul_neg, neg_neg] using hX
  have hν_sq : ∀ k, ν k ^ 2 < 1 := hermitian_eigenvalues_lt_one hY_herm hY_contr
  have hν_lt : ∀ k, ν k < 1 := fun k => by nlinarith [hν_nn k, hν_sq k]
  have hY_spec : Y = (U : Matrix n n ℂ) * diagonal (fun k => (ν k : ℂ)) * star (U : Matrix n n ℂ) := by
    simpa [U, Unitary.conjStarAlgAut_apply, Function.comp_def] using hY_herm.spectral_theorem
  have hX_spec : X = -((U : Matrix n n ℂ) * diagonal (fun k => (ν k : ℂ)) * star (U : Matrix n n ℂ)) := by
    rw [← hY_spec]; exact (neg_neg X).symm
  have hX2 : Xᴴ * X = (U : Matrix n n ℂ) * diagonal (fun k => ((ν k ^ 2 : ℝ) : ℂ)) * star (U : Matrix n n ℂ) := by
    have hY2 : Yᴴ * Y = Xᴴ * X := by simp [Y]
    have hY_herm' : Y.IsHermitian := hY_herm
    have hYsq : Yᴴ * Y = (U : Matrix n n ℂ) * diagonal (fun k => ((ν k ^ 2 : ℝ) : ℂ)) * star (U : Matrix n n ℂ) := by
      rw [hY_herm'.eq]
      conv_lhs => rw [hY_spec]
      rw [unitary_conj_mul, diagonal_mul_diagonal]
      congr 2; ext k; push_cast; ring
    exact hY2.symm.trans hYsq
  have h1X2 : 1 - Xᴴ * X = (U : Matrix n n ℂ) * diagonal (fun k => ((1 - ν k ^ 2 : ℝ) : ℂ)) * star (U : Matrix n n ℂ) := by
    have h1_eq : (1 : Matrix n n ℂ) = (U : Matrix n n ℂ) * 1 * star (U : Matrix n n ℂ) := by
      rw [mul_one]; exact (Unitary.coe_mul_star_self U).symm
    conv_lhs => rw [h1_eq, hX2]
    rw [← sub_mul, ← mul_sub]
    congr 2
    rw [← diagonal_one, diagonal_sub]
    congr 1; ext k; simp
  have hdet_num : (det (1 - Xᴴ * X)).re = ∏ k, (1 - ν k ^ 2) := by
    rw [h1X2, unitary_conj_det, det_diagonal, ← Complex.ofReal_prod, Complex.ofReal_re]
  have h1X : 1 - X = (U : Matrix n n ℂ) * diagonal (fun k => ((1 + ν k : ℝ) : ℂ)) * star (U : Matrix n n ℂ) := by
    have h1_eq : (1 : Matrix n n ℂ) = (U : Matrix n n ℂ) * 1 * star (U : Matrix n n ℂ) := by
      rw [mul_one]; exact (Unitary.coe_mul_star_self U).symm
    conv_lhs => rw [h1_eq, hX_spec, sub_neg_eq_add, ← add_mul, ← mul_add]
    congr 2
    rw [← diagonal_one, diagonal_add]
    congr 1; ext k; simp
  have hdet_1X : det (1 - X) = ((∏ k, (1 + ν k) : ℝ) : ℂ) := by
    rw [h1X, unitary_conj_det, det_diagonal]; push_cast; rfl
  have hns_1X : Complex.normSq (det (1 - X)) = ∏ k, (1 + ν k) ^ 2 := by
    rw [hdet_1X, Complex.normSq_ofReal, ← sq, Finset.prod_pow]
  have hPhi_eq : Phi X = ∑ k, harnackF (ν k) := by
    have hPhi_Y : Phi X = Phi Y := by
      dsimp [Phi, singVal]
      have hYY : Yᴴ * Y = Xᴴ * X := by simp [Y]
      simp_rw [← hYY]
    rw [hPhi_Y, phi_eq_sum_harnackF_eigenvalues hneg_psd]
  dsimp [harnackQuot]
  rw [hdet_num, hns_1X, hPhi_eq, ← Finset.sum_neg_distrib, Real.exp_sum, ← Finset.prod_div_distrib]
  refine Finset.prod_congr rfl fun k _ => ?_
  have hp : 0 < 1 + ν k := by linarith [hν_nn k]
  have hm : 0 < 1 - ν k := by linarith [hν_lt k]
  rw [Real.exp_neg, harnackF, Real.exp_log (div_pos hp hm), inv_div]
  field_simp [hp.ne', hm.ne']
  ring

private lemma unitary_mulVec_normSq {n : Type*} [Fintype n] [DecidableEq n]
    (U : unitaryGroup n ℂ) (v : n → ℂ) :
    ∑ i, Complex.normSq (((U : Matrix n n ℂ) *ᵥ v) i) = ∑ i, Complex.normSq (v i) := by
  have hdot : dotProduct (star ((U : Matrix n n ℂ) *ᵥ v)) ((U : Matrix n n ℂ) *ᵥ v) =
      dotProduct (star v) v := by
    rw [star_mulVec, ← dotProduct_mulVec, mulVec_mulVec]
    have hU : (U : Matrix n n ℂ)ᴴ * (U : Matrix n n ℂ) = 1 := Unitary.coe_star_mul_self U
    rw [hU, one_mulVec]
  have hre := congrArg Complex.re hdot
  simp only [dotProduct, Pi.star_apply, Complex.re_sum, Complex.star_def] at hre
  have hl : ∑ i, ((starRingEnd ℂ) (((U : Matrix n n ℂ) *ᵥ v) i) * ((U : Matrix n n ℂ) *ᵥ v) i).re =
      ∑ i, Complex.normSq (((U : Matrix n n ℂ) *ᵥ v) i) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mul_comm, Complex.mul_conj]; simp
  have hr : ∑ i, ((starRingEnd ℂ) (v i) * v i).re = ∑ i, Complex.normSq (v i) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mul_comm, Complex.mul_conj]; simp
  linarith

private lemma matrix_mul_vecMulVec {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℂ) (u v : n → ℂ) :
    A * vecMulVec u v = vecMulVec (A *ᵥ u) v := by
  ext i j
  simp only [mul_apply, vecMulVec_apply, mulVec, dotProduct, Finset.sum_mul, mul_assoc]

private lemma mul_diagonal_single {n : Type*} [Fintype n] [DecidableEq n]
    (M : Matrix n n ℂ) (a : n) (c : ℂ) :
    M * diagonal (Pi.single a c) = c • vecMulVec (M *ᵥ Pi.single a 1) (Pi.single a 1) := by
  ext i j
  simp only [mul_apply, diagonal_apply, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
    ↓reduceIte, Matrix.smul_apply, smul_eq_mul, vecMulVec_apply]
  by_cases hja : j = a
  · subst hja; rw [mulVec_single_one, col_apply]; simp; ring
  · simp [Pi.single_apply, hja]

private lemma det_one_sub_vecMulVec_single {n : Type*} [Fintype n] [DecidableEq n]
    (u : n → ℂ) (a : n) :
    det (1 - vecMulVec u (Pi.single a 1)) = 1 - u a := by
  let M : Matrix n n ℂ := 1 - vecMulVec u (Pi.single a 1)
  have hcol : ∀ i j, j ≠ a → M i j = if i = j then 1 else 0 := by
    intro i j hj
    dsimp [M]
    simp [Matrix.one_apply, vecMulVec_apply, hj]
  rw [det_apply']
  rw [Finset.sum_eq_single (1 : Equiv.Perm n)]
  · simp only [Equiv.Perm.sign_one, Units.val_one, Equiv.Perm.coe_one, id_eq]
    rw [Finset.prod_eq_single a]
    · simp [M, vecMulVec_apply]
    · intro j _ hja
      change M j j = 1
      rw [hcol j j hja, if_pos rfl]
    · intro ha; exact absurd (Finset.mem_univ a) ha
  · intro p _ hp
    have hex : ∃ b, b ≠ a ∧ p b ≠ b := by
      by_contra hall
      push Not at hall
      have hpa : p a = a := by
        by_contra hne
        obtain ⟨b, hb⟩ := p.surjective a
        have hba : b ≠ a := by
          intro heq; subst heq; exact hne (by simpa using hb)
        have hpb := hall b hba
        rw [hb] at hpb
        exact hba hpb.symm
      apply hp
      ext x
      by_cases hxa : x = a
      · subst hxa; exact hpa
      · exact hall x hxa
    obtain ⟨b, hba, hpb⟩ := hex
    have hMb : M (p b) b = 0 := by rw [hcol (p b) b hba, if_neg hpb]
    have hprod0 : (∏ x, M (p x) x) = 0 := Finset.prod_eq_zero (Finset.mem_univ b) hMb
    change ((Equiv.Perm.sign p : ℤ) : ℂ) • (∏ x, M (p x) x) = 0
    rw [hprod0, smul_zero]
  · intro h1; exact absurd (Finset.mem_univ 1) h1

private lemma svd_exists {n : Type*} [Fintype n] [DecidableEq n] (X : Matrix n n ℂ) :
    ∃ U : unitaryGroup n ℂ,
      X = (U : Matrix n n ℂ) * diagonal (fun k => (singVal X k : ℂ)) *
        star ((isHermitian_conjTranspose_mul_self X).eigenvectorUnitary : Matrix n n ℂ) := by
  let hH := isHermitian_conjTranspose_mul_self X
  let V : unitaryGroup n ℂ := hH.eigenvectorUnitary
  let lam := hH.eigenvalues
  let σ : n → ℝ := singVal X
  have hXHX_psd : (Xᴴ * X).PosSemidef := posSemidef_conjTranspose_mul_self X
  have hlam_nn : ∀ k, 0 ≤ lam k := hXHX_psd.eigenvalues_nonneg
  let f : n → EuclideanSpace ℂ n := fun k => WithLp.toLp 2 (X *ᵥ ⇑(hH.eigenvectorBasis k))
  have hf_inner : ∀ j k, inner ℂ (f j) (f k) =
      (lam k : ℂ) * inner ℂ (hH.eigenvectorBasis j) (hH.eigenvectorBasis k) := by
    intro j k
    rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct]
    rw [dotProduct_comm, dotProduct_comm (WithLp.ofLp (hH.eigenvectorBasis k))]
    change dotProduct (star (X *ᵥ ⇑(hH.eigenvectorBasis j))) (X *ᵥ ⇑(hH.eigenvectorBasis k)) = _
    rw [star_mulVec, ← dotProduct_mulVec, mulVec_mulVec]
    have hmul : (Xᴴ * X) *ᵥ ⇑(hH.eigenvectorBasis k) = (lam k : ℂ) • ⇑(hH.eigenvectorBasis k) := by
      simpa [RCLike.real_smul_eq_coe_smul] using hH.mulVec_eigenvectorBasis k
    rw [hmul, dotProduct_smul, smul_eq_mul]
  have hf_orth : Pairwise fun j k => inner ℂ (f j) (f k) = 0 := by
    intro j k hjk
    rw [hf_inner j k, (orthonormal_iff_ite.mp hH.eigenvectorBasis.orthonormal j k), if_neg hjk, mul_zero]
  have hf_norm : ∀ k, ‖f k‖ = σ k := by
    intro k
    have hfk : inner ℂ (f k) (f k) = (lam k : ℂ) := by
      rw [hf_inner k k, (orthonormal_iff_ite.mp hH.eigenvectorBasis.orthonormal k k), if_pos rfl, mul_one]
    have hre : ‖f k‖ ^ 2 = lam k := by
      have h1 : (inner ℂ (f k) (f k)).re = ‖f k‖ ^ 2 := by
        simpa using inner_self_eq_norm_sq (𝕜 := ℂ) (f k)
      rw [← h1, hfk, Complex.ofReal_re]
    have hsq := congrArg Real.sqrt hre
    rwa [Real.sqrt_sq (norm_nonneg _)] at hsq
  let e : n ≃ Fin (Fintype.card n) := Fintype.equivFin n
  have hf_orth' : Pairwise fun j k => inner ℂ ((f ∘ e.symm) j) ((f ∘ e.symm) k) = 0 := by
    intro j k hjk; exact hf_orth (e.symm.injective.ne hjk)
  have hfinrank : Module.finrank ℂ (EuclideanSpace ℂ n) = Fintype.card (Fin (Fintype.card n)) := by
    simp [finrank_euclideanSpace]
  let b₀ : OrthonormalBasis (Fin (Fintype.card n)) ℂ (EuclideanSpace ℂ n) :=
    InnerProductSpace.gramSchmidtOrthonormalBasis hfinrank (f ∘ e.symm)
  let b : OrthonormalBasis n ℂ (EuclideanSpace ℂ n) := b₀.reindex e.symm
  let U : unitaryGroup n ℂ :=
    ⟨(EuclideanSpace.basisFun n ℂ).toBasis.toMatrix b.toBasis,
      (EuclideanSpace.basisFun n ℂ).toMatrix_orthonormalBasis_mem_unitary b⟩
  let D : Matrix n n ℂ := diagonal (fun k => (σ k : ℂ))
  refine ⟨U, ?_⟩
  have hU_mulVec : ∀ j, (U : Matrix n n ℂ) *ᵥ Pi.single j 1 = ⇑(b j) := by
    intro j; rw [mulVec_single_one]; rfl
  have hcol_eq : ∀ j, X *ᵥ ⇑(hH.eigenvectorBasis j) =
      ((U : Matrix n n ℂ) * D * star (V : Matrix n n ℂ)) *ᵥ ⇑(hH.eigenvectorBasis j) := by
    intro j
    symm
    rw [← mulVec_mulVec, ← mulVec_mulVec, hH.star_eigenvectorUnitary_mulVec j]
    simp only [D, diagonal_mulVec_single, mul_one]
    have hsing : ∀ c : ℂ, Pi.single j c = c • Pi.single j (1 : ℂ) := fun c => by
      ext x; by_cases hx : x = j <;> simp [hx]
    rw [hsing, mulVec_smul, hU_mulVec j]
    by_cases hσ0 : σ j = 0
    · have hfn0 : ‖f j‖ = 0 := by rw [hf_norm j, hσ0]
      have hf0 : f j = 0 := norm_eq_zero.mp hfn0
      have hX0 : X *ᵥ ⇑(hH.eigenvectorBasis j) = 0 := congrArg (fun v : EuclideanSpace ℂ n => ⇑v) hf0
      rw [hσ0, Complex.ofReal_zero, zero_smul, hX0]
    · have hfn_ne : ‖f j‖ ≠ 0 := by rw [hf_norm j]; exact hσ0
      have hf_ne : (f ∘ e.symm) (e j) ≠ 0 := by simpa using norm_ne_zero_iff.mp hfn_ne
      have hbj₀ : b₀ (e j) = ((‖f j‖⁻¹ : ℝ) : ℂ) • f j := by
        have := InnerProductSpace.gramSchmidtOrthonormalBasis_apply_of_orthogonal
          hfinrank hf_orth' hf_ne
        simpa [b₀, RCLike.real_smul_eq_coe_smul] using this
      have hbj : b j = ((‖f j‖⁻¹ : ℝ) : ℂ) • f j := by
        simpa [b] using hbj₀
      have hbj_coe : ⇑(b j) = ((σ j)⁻¹ : ℂ) • (X *ᵥ ⇑(hH.eigenvectorBasis j)) := by
        have := congrArg (fun v : EuclideanSpace ℂ n => ⇑v) hbj
        simpa [f, hf_norm j] using this
      rw [hbj_coe, smul_smul, mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr hσ0), one_smul]
  apply Matrix.toEuclideanLin.injective
  apply hH.eigenvectorBasis.toBasis.ext
  intro j
  rw [toLpLin_apply, toLpLin_apply]
  exact congrArg (WithLp.toLp 2) (hcol_eq j)

theorem solution {n : Type*} [Fintype n] [DecidableEq n]
    (X : Matrix n n ℂ) (hX : IsStrictContraction X) :
    Real.exp (-Phi X) ≤ harnackQuot X ∧ harnackQuot X ≤ Real.exp (Phi X) ∧
      (harnackQuot X = Real.exp (Phi X) ↔ X.PosSemidef) ∧
      (harnackQuot X = Real.exp (-Phi X) ↔ (-X).PosSemidef) := by
  let hH := isHermitian_conjTranspose_mul_self X
  let V : unitaryGroup n ℂ := hH.eigenvectorUnitary
  let lam := hH.eigenvalues
  let σ : n → ℝ := singVal X
  have hXHX_psd : (Xᴴ * X).PosSemidef := posSemidef_conjTranspose_mul_self X
  have hlam_nn : ∀ k, 0 ≤ lam k := hXHX_psd.eigenvalues_nonneg
  have hlam_lt : ∀ k, lam k < 1 := by
    have hV_unit : IsUnit (V : Matrix n n ℂ) :=
      ⟨⟨V, star V, Unitary.coe_mul_star_self V, Unitary.coe_star_mul_self V⟩, rfl⟩
    have hdiag : diagonal (fun k => ((1 - lam k : ℝ) : ℂ)) =
        star (V : Matrix n n ℂ) * (1 - Xᴴ * X) * (V : Matrix n n ℂ) := by
      have hconj : Unitary.conjStarAlgAut ℂ _ (star V) (Xᴴ * X) =
          diagonal (fun k => (lam k : ℂ)) := by
        simpa [V, Function.comp_def] using hH.conjStarAlgAut_star_eigenvectorUnitary
      have hsub : diagonal (fun k => ((1 - lam k : ℝ) : ℂ)) =
          Unitary.conjStarAlgAut ℂ _ (star V) (1 - Xᴴ * X) := by
        rw [map_sub, map_one, hconj]
        ext i j; by_cases hij : i = j <;> simp [hij]
      rw [hsub, Unitary.conjStarAlgAut_star_apply]
    have hdiag_pd : (diagonal (fun k => ((1 - lam k : ℝ) : ℂ))).PosDef := by
      rw [hdiag]; exact hV_unit.posDef_star_left_conjugate_iff (x := 1 - Xᴴ * X) |>.mpr hX
    intro k
    have hk := posDef_diagonal_iff.mp hdiag_pd k
    rw [Complex.zero_lt_real] at hk
    linarith
  have hσ_nn : ∀ k, 0 ≤ σ k := fun k => Real.sqrt_nonneg _
  have hσ_sq : ∀ k, σ k ^ 2 = lam k := fun k => Real.sq_sqrt (hlam_nn k)
  have hσ_lt : ∀ k, σ k < 1 := fun k => by nlinarith [hσ_nn k, hσ_sq k, hlam_lt k]
  -- SVD via Gram-Schmidt on X v_k
  obtain ⟨U, hX_svd⟩ := svd_exists X
  let D : Matrix n n ℂ := diagonal (fun k => (σ k : ℂ))
  -- Reduce det(1 - X) to det(1 - W * D) with W = star V * U
  let W : unitaryGroup n ℂ := star V * U
  have h1X_conj : 1 - X = (V : Matrix n n ℂ) * (1 - (W : Matrix n n ℂ) * D) * star (V : Matrix n n ℂ) := by
    have hV_ms : (V : Matrix n n ℂ) * star (V : Matrix n n ℂ) = 1 := Unitary.coe_mul_star_self V
    have hW_coe : (W : Matrix n n ℂ) = star (V : Matrix n n ℂ) * (U : Matrix n n ℂ) := rfl
    have hterm : (V : Matrix n n ℂ) * ((W : Matrix n n ℂ) * D) * star (V : Matrix n n ℂ) = X := by
      rw [hW_coe]
      calc (V : Matrix n n ℂ) * (star (V : Matrix n n ℂ) * (U : Matrix n n ℂ) * D) * star (V : Matrix n n ℂ)
          = ((V : Matrix n n ℂ) * star (V : Matrix n n ℂ)) * (U : Matrix n n ℂ) * D * star (V : Matrix n n ℂ) := by
              simp only [mul_assoc]
        _ = (U : Matrix n n ℂ) * D * star (V : Matrix n n ℂ) := by rw [hV_ms, one_mul]
        _ = X := hX_svd.symm
    rw [mul_sub, sub_mul, mul_one, hV_ms, hterm]
  have hdet_1X : det (1 - X) = det (1 - (W : Matrix n n ℂ) * D) := by
    rw [h1X_conj, unitary_conj_det]
  -- Rank-1 Finset peeling induction
  let A_of : Finset n → Matrix n n ℂ := fun s =>
    1 - (W : Matrix n n ℂ) * diagonal (fun k => if k ∈ s then (σ k : ℂ) else 0)
  have hpeel : ∀ s : Finset n,
      (∏ k ∈ s, (1 - σ k) ≤ ‖det (A_of s)‖ ∧ ‖det (A_of s)‖ ≤ ∏ k ∈ s, (1 + σ k)) ∧
      (‖det (A_of s)‖ = ∏ k ∈ s, (1 - σ k) →
        ∀ k ∈ s, σ k ≠ 0 → (W : Matrix n n ℂ) *ᵥ Pi.single k 1 = Pi.single k 1) ∧
      (‖det (A_of s)‖ = ∏ k ∈ s, (1 + σ k) →
        ∀ k ∈ s, σ k ≠ 0 → (W : Matrix n n ℂ) *ᵥ Pi.single k 1 = -(Pi.single k 1)) := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      have hA0 : A_of ∅ = 1 := by simp [A_of]
      refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> simp [hA0]
    | @insert a s ha ih =>
      rcases ih with ⟨⟨ih_lb, ih_ub⟩, ih_eq_lb, ih_eq_ub⟩
      have hprod_pos : 0 < ∏ k ∈ s, (1 - σ k) :=
        Finset.prod_pos fun k _ => by linarith [hσ_lt k]
      have hAs_norm_pos : 0 < ‖det (A_of s)‖ := lt_of_lt_of_le hprod_pos ih_lb
      have hdetAs_ne : det (A_of s) ≠ 0 := norm_pos_iff.mp hAs_norm_pos
      have hAs_det_unit : IsUnit (det (A_of s)) := IsUnit.mk0 _ hdetAs_ne
      let e_a : n → ℂ := Pi.single a 1
      let u_a : n → ℂ := (W : Matrix n n ℂ) *ᵥ e_a
      let w : n → ℂ := (A_of s)⁻¹ *ᵥ u_a
      have hAs_mul_inv : A_of s * (A_of s)⁻¹ = 1 := mul_nonsing_inv _ hAs_det_unit
      have hAs_w : A_of s *ᵥ w = u_a := by
        dsimp [w]; rw [mulVec_mulVec, hAs_mul_inv, one_mulVec]
      let d_s : n → ℂ := fun k => if k ∈ s then (σ k : ℂ) else 0
      let d_ins : n → ℂ := fun k => if k ∈ insert a s then (σ k : ℂ) else 0
      have hdiag_diff : diagonal d_ins = diagonal d_s + diagonal (Pi.single a (σ a : ℂ)) := by
        rw [diagonal_add]
        congr 1; ext k
        by_cases hka : k = a
        · subst hka; simp [d_ins, d_s, ha]
        · simp [d_ins, d_s, hka]
      have hA_ins : A_of (insert a s) =
          A_of s * (1 - vecMulVec ((σ a : ℂ) • w) e_a) := by
        have h1 : A_of (insert a s) = A_of s - (σ a : ℂ) • vecMulVec u_a e_a := by
          change 1 - (W : Matrix n n ℂ) * diagonal d_ins =
            (1 - (W : Matrix n n ℂ) * diagonal d_s) - (σ a : ℂ) • vecMulVec u_a e_a
          rw [hdiag_diff, mul_add, mul_diagonal_single]
          abel
        have hsmul : (σ a : ℂ) • vecMulVec u_a e_a = vecMulVec ((σ a : ℂ) • u_a) e_a := by
          ext i j; simp [vecMulVec_apply]; ring
        rw [h1, mul_sub, mul_one, matrix_mul_vecMulVec, mulVec_smul, hAs_w, ← hsmul]
      let z : ℂ := 1 - (σ a : ℂ) * w a
      have hdet_ins : det (A_of (insert a s)) = det (A_of s) * z := by
        rw [hA_ins, det_mul, det_one_sub_vecMulVec_single]
        simp [z]
      have hnorm_det : ‖det (A_of (insert a s))‖ = ‖det (A_of s)‖ * ‖z‖ := by
        rw [hdet_ins, norm_mul]
      -- Norm identity: |w a|^2 + sum_{j in s} (1 - sigma_j^2) |w j|^2 + sum_{j notin insert a s} |w j|^2 = 1
      have hstarW_w : star ((W : Matrix n n ℂ)) *ᵥ w = diagonal d_s *ᵥ w + e_a := by
        have hAw : w - (W : Matrix n n ℂ) *ᵥ (diagonal d_s *ᵥ w) = (W : Matrix n n ℂ) *ᵥ e_a := by
          simpa [A_of, sub_mulVec, one_mulVec, mulVec_mulVec] using hAs_w
        have hw_eq : w = (W : Matrix n n ℂ) *ᵥ (diagonal d_s *ᵥ w + e_a) := by
          rw [mulVec_add, ← hAw]
          abel
        conv_lhs => rw [hw_eq]
        rw [mulVec_mulVec]
        have hW_sm : star (W : Matrix n n ℂ) * (W : Matrix n n ℂ) = 1 := Unitary.coe_star_mul_self W
        rw [hW_sm, one_mulVec]
      have h_norm_sum : Complex.normSq (w a) +
          ∑ j ∈ s, (1 - σ j ^ 2) * Complex.normSq (w j) +
          ∑ j ∈ Finset.univ \ insert a s, Complex.normSq (w j) = 1 := by
        have hns := unitary_mulVec_normSq (star W) w
        have hcoe : ((star W : unitaryGroup n ℂ) : Matrix n n ℂ) = star (W : Matrix n n ℂ) := rfl
        rw [hcoe, hstarW_w] at hns
        have hsplit : ∀ j, Complex.normSq ((diagonal d_s *ᵥ w + e_a) j) =
            (if j = a then 1 else 0) + (if j ∈ s then σ j ^ 2 * Complex.normSq (w j) else 0) := by
          intro j
          simp only [Pi.add_apply, mulVec_diagonal, e_a, d_s]
          by_cases hja : j = a
          · subst hja; simp [ha]
          · by_cases hjs : j ∈ s
            · simp only [hja, hjs, ↓reduceIte, Pi.single_apply, add_zero, zero_add]
              rw [Complex.normSq_mul, Complex.normSq_ofReal, sq]
            · simp [hja, hjs, Pi.single_apply]
        have hsplit_w : ∑ j, Complex.normSq (w j) =
            Complex.normSq (w a) + ∑ j ∈ s, Complex.normSq (w j) +
              ∑ j ∈ Finset.univ \ insert a s, Complex.normSq (w j) := by
          have hsub : insert a s ⊆ (Finset.univ : Finset n) := Finset.subset_univ _
          rw [← Finset.sum_sdiff hsub, Finset.sum_insert ha]
          ring
        have hrhs : ∑ j, Complex.normSq ((diagonal d_s *ᵥ w + e_a) j) =
            1 + ∑ j ∈ s, σ j ^ 2 * Complex.normSq (w j) := by
          simp_rw [hsplit]
          rw [Finset.sum_add_distrib]
          simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Finset.sum_ite_mem, Finset.univ_inter]
        rw [hsplit_w, hrhs] at hns
        have hsum_eq : ∑ j ∈ s, (1 - σ j ^ 2) * Complex.normSq (w j) =
            ∑ j ∈ s, Complex.normSq (w j) - ∑ j ∈ s, σ j ^ 2 * Complex.normSq (w j) := by
          rw [← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun j _ => by ring
        linarith
      have h_s_nn : 0 ≤ ∑ j ∈ s, (1 - σ j ^ 2) * Complex.normSq (w j) :=
        Finset.sum_nonneg fun j _ => mul_nonneg (by nlinarith [hσ_nn j, hσ_lt j]) (Complex.normSq_nonneg _)
      have h_comp_nn : 0 ≤ ∑ j ∈ Finset.univ \ insert a s, Complex.normSq (w j) :=
        Finset.sum_nonneg fun j _ => Complex.normSq_nonneg _
      have hwa_ns_le : Complex.normSq (w a) ≤ 1 := by linarith
      have hwa_norm_le : ‖w a‖ ≤ 1 := by
        have h1 : ‖w a‖ ^ 2 ≤ 1 ^ 2 := by
          simpa [Complex.sq_norm] using hwa_ns_le
        nlinarith [norm_nonneg (w a)]
      have hwa_re_abs : -1 ≤ (w a).re ∧ (w a).re ≤ 1 := by
        have hsq : (w a).re ^ 2 ≤ 1 := by
          have := Complex.re_sq_le_normSq (w a)
          linarith
        exact ⟨by nlinarith, by nlinarith⟩
      have hz_lb : 1 - σ a ≤ ‖z‖ := by
        have hre : 1 - σ a ≤ z.re := by
          dsimp [z]
          simp only [Complex.sub_re, Complex.one_re, Complex.mul_re, Complex.ofReal_re,
            Complex.ofReal_im, zero_mul, sub_zero]
          nlinarith [hσ_nn a, hwa_re_abs.2]
        exact le_trans hre (Complex.re_le_norm z)
      have hz_ub : ‖z‖ ≤ 1 + σ a := by
        calc ‖1 - (σ a : ℂ) * w a‖
            ≤ ‖(1 : ℂ)‖ + ‖(σ a : ℂ) * w a‖ := norm_sub_le _ _
          _ = 1 + σ a * ‖w a‖ := by
              rw [norm_one, norm_mul, Complex.norm_real, Real.norm_of_nonneg (hσ_nn a)]
          _ ≤ 1 + σ a * 1 := by
              gcongr; exact hσ_nn a
          _ = 1 + σ a := by ring
      have h_ins_lb : ∏ k ∈ insert a s, (1 - σ k) ≤ ‖det (A_of (insert a s))‖ := by
        rw [Finset.prod_insert ha, hnorm_det, mul_comm ‖det (A_of s)‖]
        exact mul_le_mul hz_lb ih_lb hprod_pos.le (by linarith [hz_lb, hσ_lt a])
      have h_ins_ub : ‖det (A_of (insert a s))‖ ≤ ∏ k ∈ insert a s, (1 + σ k) := by
        rw [Finset.prod_insert ha, hnorm_det, mul_comm ‖det (A_of s)‖]
        exact mul_le_mul hz_ub ih_ub hAs_norm_pos.le (by linarith [hσ_nn a])
      refine ⟨⟨h_ins_lb, h_ins_ub⟩, ?_, ?_⟩
      · intro heq k hk hσk
        rw [Finset.prod_insert ha, hnorm_det, mul_comm ‖det (A_of s)‖] at heq
        have hz_pos : 0 < 1 - σ a := by linarith [hσ_lt a]
        have hpair := mul_eq_mul_of_ge hz_pos hprod_pos hz_lb ih_lb heq
        have h_eq_z : ‖z‖ = 1 - σ a := hpair.1
        have h_eq_As : ‖det (A_of s)‖ = ∏ j ∈ s, (1 - σ j) := hpair.2
        rcases Finset.mem_insert.mp hk with rfl | hks
        · have hwa_re1 : (w k).re = 1 := by
            have hre1 : 1 - σ k ≤ z.re := by
              dsimp [z]; simp [Complex.sub_re, Complex.mul_re]; nlinarith [hσ_nn k, hwa_re_abs.2]
            have hre2 : z.re ≤ ‖z‖ := Complex.re_le_norm z
            have hz_re : z.re = 1 - σ k := by linarith
            dsimp [z] at hz_re
            simp only [Complex.sub_re, Complex.one_re, Complex.mul_re, Complex.ofReal_re,
              Complex.ofReal_im, zero_mul, sub_zero] at hz_re
            have hσk_pos : 0 < σ k := lt_of_le_of_ne (hσ_nn k) (Ne.symm hσk)
            nlinarith
          have hwa_im0 : (w k).im = 0 := by
            have hns := hwa_ns_le
            rw [Complex.normSq_apply, hwa_re1] at hns
            nlinarith only [hns]
          have hwa_eq1 : w k = 1 := Complex.ext hwa_re1 hwa_im0
          have hwa_ns1 : Complex.normSq (w k) = 1 := by rw [hwa_eq1, Complex.normSq_one]
          have h_s0 : ∑ j ∈ s, (1 - σ j ^ 2) * Complex.normSq (w j) = 0 := by
            linarith only [h_norm_sum, hwa_ns1, h_s_nn, h_comp_nn]
          have h_c0 : ∑ j ∈ Finset.univ \ insert k s, Complex.normSq (w j) = 0 := by
            linarith only [h_norm_sum, hwa_ns1, h_s_nn, h_comp_nn]
          have hw_zero : ∀ j, j ≠ k → w j = 0 := by
            intro j hjk
            by_cases hjs : j ∈ s
            · have hnn : ∀ r ∈ s, 0 ≤ (1 - σ r ^ 2) * Complex.normSq (w r) := fun r _ =>
                mul_nonneg (by nlinarith only [hσ_nn r, hσ_lt r]) (Complex.normSq_nonneg _)
              have hj0 := (Finset.sum_eq_zero_iff_of_nonneg hnn).mp h_s0 j hjs
              have h1s : 0 < 1 - σ j ^ 2 := by nlinarith only [hσ_nn j, hσ_lt j]
              have hnsj : Complex.normSq (w j) = 0 := by
                rcases mul_eq_zero.mp hj0 with h0 | h0
                · linarith only [h1s, h0]
                · exact h0
              exact Complex.normSq_eq_zero.mp hnsj
            · have hj_diff : j ∈ Finset.univ \ insert k s := by
                simp [Finset.mem_sdiff, Finset.mem_insert, hjk, hjs]
              have hj0 := (Finset.sum_eq_zero_iff_of_nonneg fun r _ =>
                Complex.normSq_nonneg _).mp h_c0 j hj_diff
              exact Complex.normSq_eq_zero.mp hj0
          have hw_single : w = e_a := by
            ext j
            by_cases hjk : j = k
            · subst hjk; simp [e_a, hwa_eq1]
            · simp [e_a, hjk, hw_zero j hjk]
          change u_a = e_a
          rw [← hAs_w, hw_single]
          have hds_e : diagonal d_s *ᵥ e_a = 0 := by
            ext j; simp [e_a, d_s, ha]
          change (1 - (W : Matrix n n ℂ) * diagonal d_s) *ᵥ e_a = e_a
          rw [sub_mulVec, one_mulVec, ← mulVec_mulVec, hds_e, mulVec_zero, sub_zero]
        · exact ih_eq_lb h_eq_As k hks hσk
      · intro heq k hk hσk
        rw [Finset.prod_insert ha, hnorm_det, mul_comm ‖det (A_of s)‖] at heq
        have h_s_ub_pos : 0 < ∏ j ∈ s, (1 + σ j) :=
          Finset.prod_pos fun j _ => by linarith [hσ_nn j]
        have hz_pos_norm : 0 < ‖z‖ := by
          have hz_pos1 : 0 < 1 - σ a := by linarith [hσ_lt a]
          linarith [hz_lb]
        have hpair := mul_eq_mul_of_le hz_pos_norm hAs_norm_pos hz_ub ih_ub heq
        have h_eq_z : ‖z‖ = 1 + σ a := hpair.1
        have h_eq_As : ‖det (A_of s)‖ = ∏ j ∈ s, (1 + σ j) := hpair.2
        rcases Finset.mem_insert.mp hk with rfl | hks
        · have hns_z : Complex.normSq z = (1 + σ k) ^ 2 := by
            rw [Complex.normSq_eq_norm_sq, h_eq_z]
          have hns_exp : Complex.normSq z =
              1 - 2 * σ k * (w k).re + σ k ^ 2 * Complex.normSq (w k) := by
            dsimp [z]
            rw [Complex.normSq_apply]
            simp only [Complex.sub_re, Complex.one_re, Complex.mul_re, Complex.ofReal_re,
              Complex.ofReal_im, zero_mul, sub_zero, Complex.sub_im, Complex.one_im, Complex.mul_im,
              zero_add]
            rw [Complex.normSq_apply]
            ring
          have hσk_pos : 0 < σ k := lt_of_le_of_ne (hσ_nn k) (Ne.symm hσk)
          have hwa_re_neg1 : (w k).re = -1 :=
            real_eq_neg_one_of_sq_eq hσk_pos hwa_ns_le hwa_re_abs.1 (hns_z.symm.trans hns_exp)
          have hwa_im0 : (w k).im = 0 := by
            have hns := hwa_ns_le
            rw [Complex.normSq_apply, hwa_re_neg1] at hns
            nlinarith only [hns]
          have hwa_eq : w k = -1 := Complex.ext (by simpa using hwa_re_neg1) (by simpa using hwa_im0)
          have hwa_ns1 : Complex.normSq (w k) = 1 := by rw [hwa_eq, Complex.normSq_neg, Complex.normSq_one]
          have h_s0 : ∑ j ∈ s, (1 - σ j ^ 2) * Complex.normSq (w j) = 0 := by
            linarith only [h_norm_sum, hwa_ns1, h_s_nn, h_comp_nn]
          have h_c0 : ∑ j ∈ Finset.univ \ insert k s, Complex.normSq (w j) = 0 := by
            linarith only [h_norm_sum, hwa_ns1, h_s_nn, h_comp_nn]
          have hw_zero : ∀ j, j ≠ k → w j = 0 := by
            intro j hjk
            by_cases hjs : j ∈ s
            · have hnn : ∀ r ∈ s, 0 ≤ (1 - σ r ^ 2) * Complex.normSq (w r) := fun r _ =>
                mul_nonneg (by nlinarith only [hσ_nn r, hσ_lt r]) (Complex.normSq_nonneg _)
              have hj0 := (Finset.sum_eq_zero_iff_of_nonneg hnn).mp h_s0 j hjs
              have h1s : 0 < 1 - σ j ^ 2 := by nlinarith only [hσ_nn j, hσ_lt j]
              rcases mul_eq_zero.mp hj0 with h0 | h0
              · linarith only [h1s, h0]
              · exact Complex.normSq_eq_zero.mp h0
            · have hj_diff : j ∈ Finset.univ \ insert k s := by
                simp [Finset.mem_sdiff, Finset.mem_insert, hjk, hjs]
              have hj0 := (Finset.sum_eq_zero_iff_of_nonneg fun r _ =>
                Complex.normSq_nonneg _).mp h_c0 j hj_diff
              exact Complex.normSq_eq_zero.mp hj0
          have hw_single : w = -e_a := by
            ext j
            by_cases hjk : j = k
            · subst hjk; simp [e_a, hwa_eq]
            · simp [e_a, hjk, hw_zero j hjk]
          change u_a = -e_a
          rw [← hAs_w, hw_single]
          have hds_e : diagonal d_s *ᵥ (-e_a) = 0 := by
            have h1 : diagonal d_s *ᵥ e_a = 0 := by ext j; simp [e_a, d_s, ha]
            rw [mulVec_neg, h1, neg_zero]
          change (1 - (W : Matrix n n ℂ) * diagonal d_s) *ᵥ (-e_a) = -e_a
          rw [sub_mulVec, one_mulVec, ← mulVec_mulVec, hds_e, mulVec_zero, sub_zero]
        · exact ih_eq_ub h_eq_As k hks hσk
  rcases hpeel Finset.univ with ⟨⟨h_lb, h_ub⟩, h_eq_lb, h_eq_ub⟩
  have hA_univ : A_of Finset.univ = 1 - (W : Matrix n n ℂ) * D := by
    simp [A_of, D]
  rw [hA_univ, ← hdet_1X] at h_lb h_ub h_eq_lb h_eq_ub
  -- Express det(1 - X*X) and exp(Phi X) in terms of σ
  have hdet_XX : (det (1 - Xᴴ * X)).re = ∏ k, (1 - σ k ^ 2) := by
    have hXHX_spec : Xᴴ * X = (V : Matrix n n ℂ) * diagonal (fun k => (lam k : ℂ)) * star (V : Matrix n n ℂ) := by
      simpa [V, Unitary.conjStarAlgAut_apply, Function.comp_def] using hH.spectral_theorem
    have h1_eq : (1 : Matrix n n ℂ) = (V : Matrix n n ℂ) * 1 * star (V : Matrix n n ℂ) := by
      rw [mul_one]; exact (Unitary.coe_mul_star_self V).symm
    have h1XX : 1 - Xᴴ * X = (V : Matrix n n ℂ) * diagonal (fun k => ((1 - lam k : ℝ) : ℂ)) * star (V : Matrix n n ℂ) := by
      conv_lhs => rw [h1_eq, hXHX_spec]
      rw [← sub_mul, ← mul_sub]; congr 2
      rw [← diagonal_one, diagonal_sub]; congr 1; ext k; simp
    rw [h1XX, unitary_conj_det, det_diagonal, ← Complex.ofReal_prod, Complex.ofReal_re]
    refine Finset.prod_congr rfl fun k _ => ?_
    rw [hσ_sq k]
  have h_num_pos : 0 < ∏ k, (1 - σ k ^ 2) := Finset.prod_pos fun k _ => by nlinarith [hσ_nn k, hσ_lt k]
  have h_lb_pos : 0 < ∏ k, (1 - σ k) := Finset.prod_pos fun k _ => by linarith [hσ_lt k]
  have h_ub_pos : 0 < ∏ k, (1 + σ k) := Finset.prod_pos fun k _ => by linarith [hσ_nn k]
  have h_det_pos : 0 < ‖det (1 - X)‖ := lt_of_lt_of_le h_lb_pos h_lb
  have hns_det : Complex.normSq (det (1 - X)) = ‖det (1 - X)‖ ^ 2 := Complex.normSq_eq_norm_sq _
  have h_exp_Phi : Real.exp (Phi X) = (∏ k, (1 - σ k ^ 2)) / (∏ k, (1 - σ k)) ^ 2 := by
    rw [Phi, Real.exp_sum]
    have hprod_eq : ∏ k, Real.exp (harnackF (σ k)) = ∏ k, (1 - σ k ^ 2) / (1 - σ k) ^ 2 := by
      refine Finset.prod_congr rfl fun k _ => ?_
      have hp : 0 < 1 + σ k := by linarith [hσ_nn k]
      have hm : 0 < 1 - σ k := by linarith [hσ_lt k]
      rw [harnackF, Real.exp_log (div_pos hp hm)]
      field_simp [hp.ne', hm.ne']; ring
    rw [hprod_eq, Finset.prod_div_distrib, Finset.prod_pow]
  have h_exp_negPhi : Real.exp (-Phi X) = (∏ k, (1 - σ k ^ 2)) / (∏ k, (1 + σ k)) ^ 2 := by
    rw [Phi, ← Finset.sum_neg_distrib, Real.exp_sum]
    have hprod_eq : ∏ k, Real.exp (-harnackF (σ k)) = ∏ k, (1 - σ k ^ 2) / (1 + σ k) ^ 2 := by
      refine Finset.prod_congr rfl fun k _ => ?_
      have hp : 0 < 1 + σ k := by linarith [hσ_nn k]
      have hm : 0 < 1 - σ k := by linarith [hσ_lt k]
      rw [Real.exp_neg, harnackF, Real.exp_log (div_pos hp hm), inv_div]
      field_simp [hp.ne', hm.ne']; ring
    rw [hprod_eq, Finset.prod_div_distrib, Finset.prod_pow]
  have hq_eq : harnackQuot X = (∏ k, (1 - σ k ^ 2)) / ‖det (1 - X)‖ ^ 2 := by
    dsimp [harnackQuot]; rw [hdet_XX, hns_det]
  have h_lower : Real.exp (-Phi X) ≤ harnackQuot X := by
    rw [hq_eq, h_exp_negPhi]
    apply div_le_div_of_nonneg_left h_num_pos.le (sq_pos_of_pos h_det_pos)
    exact pow_le_pow_left₀ h_det_pos.le h_ub 2
  have h_upper : harnackQuot X ≤ Real.exp (Phi X) := by
    rw [hq_eq, h_exp_Phi]
    apply div_le_div_of_nonneg_left h_num_pos.le (sq_pos_of_pos h_lb_pos)
    exact pow_le_pow_left₀ h_lb_pos.le h_lb 2
  refine ⟨h_lower, h_upper, ?_, ?_⟩
  · constructor
    · intro heq
      rw [hq_eq, h_exp_Phi] at heq
      have hsq_eq : ‖det (1 - X)‖ ^ 2 = (∏ k, (1 - σ k)) ^ 2 := by
        have hinv : (‖det (1 - X)‖ ^ 2)⁻¹ = ((∏ k, (1 - σ k)) ^ 2)⁻¹ :=
          mul_left_cancel₀ h_num_pos.ne' (by simpa [div_eq_mul_inv] using heq)
        exact inv_injective hinv
      have hnorm_eq : ‖det (1 - X)‖ = ∏ k, (1 - σ k) := by
        nlinarith [h_det_pos, h_lb_pos]
      have hWcol := h_eq_lb hnorm_eq
      have hWD : (W : Matrix n n ℂ) * D = D := by
        apply Matrix.ext_col
        intro k
        rw [← mulVec_single_one, ← mulVec_single_one]
        by_cases hσ0 : σ k = 0
        · rw [← mulVec_mulVec]; simp [D, hσ0]
        · rw [← mulVec_mulVec]; simp only [D, diagonal_mulVec_single, mul_one]
          have hsing : ∀ c : ℂ, Pi.single k c = c • Pi.single k (1 : ℂ) := fun c => by
            ext x; by_cases hx : x = k <;> simp [hx]
          rw [hsing, mulVec_smul, hWcol k (Finset.mem_univ k) hσ0]
      have hX_psd_form : X = (V : Matrix n n ℂ) * D * star (V : Matrix n n ℂ) := by
        have hUD : (U : Matrix n n ℂ) * D = (V : Matrix n n ℂ) * D := by
          have hW_coe : (W : Matrix n n ℂ) = star (V : Matrix n n ℂ) * (U : Matrix n n ℂ) := rfl
          have hV_ms : (V : Matrix n n ℂ) * star (V : Matrix n n ℂ) = 1 := Unitary.coe_mul_star_self V
          calc (U : Matrix n n ℂ) * D
              = ((V : Matrix n n ℂ) * star (V : Matrix n n ℂ)) * ((U : Matrix n n ℂ) * D) := by
                  rw [hV_ms, one_mul]
            _ = (V : Matrix n n ℂ) * ((W : Matrix n n ℂ) * D) := by
                  rw [hW_coe]; simp only [mul_assoc]
            _ = (V : Matrix n n ℂ) * D := by rw [hWD]
        rw [hX_svd, hUD]
      have hD_psd : D.PosSemidef := by
        rw [posSemidef_diagonal_iff]
        intro k; rw [Complex.zero_le_real]; exact hσ_nn k
      rw [hX_psd_form]
      have hstar : star (V : Matrix n n ℂ) = (V : Matrix n n ℂ)ᴴ := rfl
      rw [hstar]
      exact hD_psd.mul_mul_conjTranspose_same (V : Matrix n n ℂ)
    · intro hpsd
      exact posSemidef_harnackQuot_eq hpsd hX
  · constructor
    · intro heq
      rw [hq_eq, h_exp_negPhi] at heq
      have hsq_eq : ‖det (1 - X)‖ ^ 2 = (∏ k, (1 + σ k)) ^ 2 := by
        have hinv : (‖det (1 - X)‖ ^ 2)⁻¹ = ((∏ k, (1 + σ k)) ^ 2)⁻¹ :=
          mul_left_cancel₀ h_num_pos.ne' (by simpa [div_eq_mul_inv] using heq)
        exact inv_injective hinv
      have hnorm_eq : ‖det (1 - X)‖ = ∏ k, (1 + σ k) := by
        nlinarith [h_det_pos, h_ub_pos]
      have hWcol := h_eq_ub hnorm_eq
      have hWD : (W : Matrix n n ℂ) * D = -D := by
        apply Matrix.ext_col
        intro k
        rw [← mulVec_single_one, ← mulVec_single_one]
        by_cases hσ0 : σ k = 0
        · rw [← mulVec_mulVec]; simp [D, hσ0]
        · rw [← mulVec_mulVec, neg_mulVec]
          simp only [D, diagonal_mulVec_single, mul_one]
          have hsing : ∀ c : ℂ, Pi.single k c = c • Pi.single k (1 : ℂ) := fun c => by
            ext x; by_cases hx : x = k <;> simp [hx]
          rw [hsing, mulVec_smul, hWcol k (Finset.mem_univ k) hσ0, smul_neg]
      have hnegX_psd_form : -X = (V : Matrix n n ℂ) * D * star (V : Matrix n n ℂ) := by
        have hUD : (U : Matrix n n ℂ) * D = -((V : Matrix n n ℂ) * D) := by
          have hW_coe : (W : Matrix n n ℂ) = star (V : Matrix n n ℂ) * (U : Matrix n n ℂ) := rfl
          have hV_ms : (V : Matrix n n ℂ) * star (V : Matrix n n ℂ) = 1 := Unitary.coe_mul_star_self V
          calc (U : Matrix n n ℂ) * D
              = ((V : Matrix n n ℂ) * star (V : Matrix n n ℂ)) * ((U : Matrix n n ℂ) * D) := by
                  rw [hV_ms, one_mul]
            _ = (V : Matrix n n ℂ) * ((W : Matrix n n ℂ) * D) := by
                  rw [hW_coe]; simp only [mul_assoc]
            _ = (V : Matrix n n ℂ) * (-D) := by rw [hWD]
            _ = -((V : Matrix n n ℂ) * D) := by rw [mul_neg]
        rw [hX_svd, hUD, neg_mul, neg_neg]
      have hD_psd : D.PosSemidef := by
        rw [posSemidef_diagonal_iff]
        intro k; rw [Complex.zero_le_real]; exact hσ_nn k
      rw [hnegX_psd_form]
      have hstar : star (V : Matrix n n ℂ) = (V : Matrix n n ℂ)ᴴ := rfl
      rw [hstar]
      exact hD_psd.mul_mul_conjTranspose_same (V : Matrix n n ℂ)
    · intro hneg_psd
      exact neg_posSemidef_harnackQuot_eq hneg_psd hX
