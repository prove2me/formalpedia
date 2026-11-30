-- Prove2me | solution 1 for CliffordCert.Optimal.LB.pd_protocol_lower_bound
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T22:14:08.365408+00:00
-- url     : https://prove2.me/submissions/b08f2ec9-e21c-42f3-8979-e9e0de199fc4

import Theorems.hex_42.hex_db.Thm_CliffordCert_Optimal_Tools_hermitian_norm_facts
import Theorems.hex_07.hex_66.Thm_CliffordCert_Optimal_Tools_channel_whitened_contraction
import Theorems.hex_18.hex_ec.Thm_CliffordCert_Optimal_Tools_lecam_chi_square
import Theorems.hex_d4.hex_48.Thm_CliffordCert_Optimal_Tools_rademacher_matrix_bound
import Theorems.hex_1e.hex_ee.Thm_CliffordCert_Optimal_pauli_coordinates
import Theorems.hex_41.hex_96.Thm_CliffordCert_Optimal_UB_pauli_mul
set_option autoImplicit false
noncomputable section
open scoped BigOperators Matrix ComplexOrder
open CliffordCert.Optimal
namespace LBF
lemma channel_psd {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    (Φ : Mat I →ₗ[ℂ] Mat J) (hΦ : WildeQIT.EntBreaking.IsQuantumChannel Φ)
    (A : Mat I) (hA : A.PosSemidef) : (Φ A).PosSemidef := by
  have hX : (A.submatrix (fun p : Fin 1 × I => p.2) (fun p : Fin 1 × I => p.2)).PosSemidef := by
    have := hA.submatrix (Equiv.uniqueProd I (Fin 1))
    exact this
  have h := hΦ.1 1 _ hX
  have h2 := h.submatrix (fun i : J => ((0 : Fin 1), i))
  convert h2 using 1
  ext a b
  simp [QAlgorithms.idTensorSuperop, Matrix.submatrix]
  rfl
end LBF
namespace LBF
lemma spec_form {I : Type} [Fintype I] [DecidableEq I] {S : Mat I} (hS : S.IsHermitian) :
    S = (hS.eigenvectorUnitary : Mat I) * Matrix.diagonal (fun i => ((hS.eigenvalues i : ℝ) : ℂ)) *
      star (hS.eigenvectorUnitary : Mat I) := by
  conv_lhs => rw [hS.spectral_theorem]
  simp [Unitary.conjStarAlgAut_apply]
  rfl
lemma U_star_U {I : Type} [Fintype I] [DecidableEq I] {S : Mat I} (hS : S.IsHermitian) :
    star (hS.eigenvectorUnitary : Mat I) * (hS.eigenvectorUnitary : Mat I) = 1 :=
  Unitary.coe_star_mul_self _
lemma U_U_star {I : Type} [Fintype I] [DecidableEq I] {S : Mat I} (hS : S.IsHermitian) :
    (hS.eigenvectorUnitary : Mat I) * star (hS.eigenvectorUnitary : Mat I) = 1 :=
  Unitary.coe_mul_star_self _
lemma conj_mul {I : Type} [Fintype I] [DecidableEq I] (U X Y : Mat I) (h : star U * U = 1) :
    (U * X * star U) * (U * Y * star U) = U * (X * Y) * star U := by
  rw [show (U * X * star U) * (U * Y * star U) = U * X * (star U * U) * Y * star U by
    simp only [Matrix.mul_assoc], h, Matrix.mul_one]
  simp only [Matrix.mul_assoc]
lemma rpow_quarter_id (x : ℝ) (hx : 0 < x) :
    x ^ (-(1/4 : ℝ)) * x ^ (-(1/4 : ℝ)) * x ^ (-(1/4 : ℝ)) * x ^ (-(1/4 : ℝ)) * x = 1 := by
  have h1 : x = x ^ (1 : ℝ) := (Real.rpow_one x).symm
  calc x ^ (-(1/4 : ℝ)) * x ^ (-(1/4 : ℝ)) * x ^ (-(1/4 : ℝ)) * x ^ (-(1/4 : ℝ)) * x
      = x ^ (-(1/4 : ℝ)) * x ^ (-(1/4 : ℝ)) * x ^ (-(1/4 : ℝ)) * x ^ (-(1/4 : ℝ)) * x ^ (1 : ℝ) := by
        rw [← h1]
    _ = x ^ (-(1/4 : ℝ) + -(1/4 : ℝ) + -(1/4 : ℝ) + -(1/4 : ℝ) + 1) := by
        rw [Real.rpow_add hx, Real.rpow_add hx, Real.rpow_add hx, Real.rpow_add hx]
    _ = 1 := by norm_num
lemma exists_inv_fourth_root {I : Type} [Fintype I] [DecidableEq I] (S : Mat I) (hS : S.PosDef) :
    ∃ b : Mat I, b.PosDef ∧ b * b * b * b * S = 1 := by
  set U : Mat I := (hS.1.eigenvectorUnitary : Mat I)
  set lam := hS.1.eigenvalues
  have hlam : ∀ i, 0 < lam i := hS.eigenvalues_pos
  set D : Mat I := Matrix.diagonal (fun i => (((lam i) ^ (-(1/4 : ℝ)) : ℝ) : ℂ))
  have hUU : star U * U = 1 := U_star_U hS.1
  have hUU' : U * star U = 1 := U_U_star hS.1
  have hSf : S = U * Matrix.diagonal (fun i => ((lam i : ℝ) : ℂ)) * star U := spec_form hS.1
  have key : (U * D * star U) * (U * D * star U) * (U * D * star U) * (U * D * star U) * S = 1 := by
    rw [hSf, conj_mul _ _ _ hUU, conj_mul _ _ _ hUU, conj_mul _ _ _ hUU, conj_mul _ _ _ hUU]
    have : D * D * D * D * Matrix.diagonal (fun i => ((lam i : ℝ) : ℂ)) = 1 := by
      simp only [D, Matrix.diagonal_mul_diagonal]
      rw [← Matrix.diagonal_one]
      congr 1; funext i
      have := rpow_quarter_id (lam i) (hlam i)
      exact_mod_cast this
    rw [this, Matrix.mul_one, hUU']
  refine ⟨U * D * star U, ?_, key⟩
  have hD : D.PosSemidef := by
    rw [Matrix.posSemidef_diagonal_iff]
    intro i
    have : (0 : ℝ) ≤ (lam i) ^ (-(1/4 : ℝ)) := Real.rpow_nonneg (hlam i).le _
    exact_mod_cast this
  have hpsd : (U * D * star U).PosSemidef := by
    have := hD.mul_mul_conjTranspose_same U
    simpa [Matrix.star_eq_conjTranspose] using this
  rw [hpsd.posDef_iff_isUnit, Matrix.isUnit_iff_isUnit_det]
  apply Matrix.isUnit_det_of_right_inverse (B := (U * D * star U) * (U * D * star U) * (U * D * star U) * S)
  rw [← key]; simp only [Matrix.mul_assoc]
end LBF
namespace LBF
lemma channel_herm {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    (Φ : Mat I →ₗ[ℂ] Mat J) (hΦ : WildeQIT.EntBreaking.IsQuantumChannel Φ)
    (A : Mat I) (hA : A.IsHermitian) : (Φ A).IsHermitian := by
  set U : Mat I := (hA.eigenvectorUnitary : Mat I)
  set lam := hA.eigenvalues
  have hAf : A = U * Matrix.diagonal (fun i => ((lam i : ℝ) : ℂ)) * star U := spec_form hA
  set P : Mat I := U * Matrix.diagonal (fun i => ((max (lam i) 0 : ℝ) : ℂ)) * star U
  set N : Mat I := U * Matrix.diagonal (fun i => ((max (-lam i) 0 : ℝ) : ℂ)) * star U
  have hPN : A = P - N := by
    rw [hAf, ← Matrix.sub_mul, ← Matrix.mul_sub, Matrix.diagonal_sub]
    congr 3; funext i
    have := max_zero_sub_max_neg_zero_eq_self (lam i)
    exact_mod_cast this.symm
  have hP : P.PosSemidef := by
    have h : (Matrix.diagonal (fun i => ((max (lam i) 0 : ℝ) : ℂ))).PosSemidef := by
      rw [Matrix.posSemidef_diagonal_iff]; intro i
      exact_mod_cast (le_max_right _ _)
    show (U * _ * star U).PosSemidef
    rw [Matrix.star_eq_conjTranspose]; exact h.mul_mul_conjTranspose_same U
  have hN : N.PosSemidef := by
    have h : (Matrix.diagonal (fun i => ((max (-lam i) 0 : ℝ) : ℂ))).PosSemidef := by
      rw [Matrix.posSemidef_diagonal_iff]; intro i
      exact_mod_cast (le_max_right _ _)
    show (U * _ * star U).PosSemidef
    rw [Matrix.star_eq_conjTranspose]; exact h.mul_mul_conjTranspose_same U
  rw [hPN, map_sub]
  exact (channel_psd Φ hΦ P hP).isHermitian.sub (channel_psd Φ hΦ N hN).isHermitian
lemma comm_of_fourth {J : Type} [Fintype J] [DecidableEq J] (b S : Mat J)
    (h : b * b * b * b * S = 1) : b * S = S * b := by
  have h' : S * (b * b * b * b) = 1 := mul_eq_one_comm.mp h
  calc b * S = (S * (b * b * b * b)) * b * S := by rw [h', Matrix.one_mul]
    _ = S * b * (b * b * b * b * S) := by simp only [Matrix.mul_assoc]
    _ = S * b := by rw [h, Matrix.mul_one]
lemma trace_whiten_left {J : Type} [Fintype J] [DecidableEq J] (b S Y : Mat J)
    (h : b * b * b * b * S = 1) : Matrix.trace (b * S * b * (b * Y * b)) = Matrix.trace Y := by
  have hc := comm_of_fourth b S h
  have e1 : b * (b * S * b * (b * Y)) = (b * b * b * b * S) * Y := by
    calc b * (b * S * b * (b * Y)) = b * b * (S * b) * b * Y := by simp only [Matrix.mul_assoc]
      _ = b * b * (b * S) * b * Y := by rw [hc]
      _ = b * b * b * (S * b) * Y := by simp only [Matrix.mul_assoc]
      _ = b * b * b * (b * S) * Y := by rw [hc]
      _ = (b * b * b * b * S) * Y := by simp only [Matrix.mul_assoc]
  rw [show b * S * b * (b * Y * b) = (b * S * b * (b * Y)) * b by simp only [Matrix.mul_assoc],
    Matrix.trace_mul_comm, e1, h, Matrix.one_mul]
lemma trace_whiten_right {J : Type} [Fintype J] [DecidableEq J] (b S Y : Mat J)
    (h : b * b * b * b * S = 1) : Matrix.trace (b * Y * b * (b * S * b)) = Matrix.trace Y := by
  rw [Matrix.trace_mul_comm]; exact trace_whiten_left b S Y h
lemma retrace_sq_herm {J : Type} [Fintype J] (Y : Mat J) (hY : Y.IsHermitian) :
    (Matrix.trace (Y * Y)).re = ∑ a, ∑ b, ‖Y a b‖ ^ 2 := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Complex.re_sum]
  apply Finset.sum_congr rfl; intro a _
  apply Finset.sum_congr rfl; intro b _
  have : Y b a = star (Y a b) := by
    have := congrFun (congrFun hY b) a
    simpa [Matrix.conjTranspose_apply] using this.symm
  rw [this, Complex.star_def, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
end LBF
namespace LBF
section gram
variable {I J ι : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] [Fintype ι]
def cX (e : ι → Mat I) (x : ι → ℝ) : Mat I := ∑ v, ((x v : ℝ) : ℂ) • e v
lemma trace_expand {K : Type} [Fintype K] (A B : ι → Mat K) (x y : ι → ℝ) :
    (Matrix.trace ((∑ v, ((x v : ℝ) : ℂ) • A v) * (∑ w, ((y w : ℝ) : ℂ) • B w))).re =
      ∑ v, ∑ w, x v * y w * (Matrix.trace (A v * B w)).re := by
  rw [Finset.sum_mul]
  simp_rw [Finset.mul_sum]
  simp only [Matrix.trace_sum, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.trace_smul, Complex.re_sum, smul_eq_mul]
  apply Finset.sum_congr rfl; intro v _
  apply Finset.sum_congr rfl; intro w _
  simp only [Complex.re_ofReal_mul]; ring
lemma lin_cX (Λ : Mat I →ₗ[ℂ] Mat J) (e : ι → Mat I) (x : ι → ℝ) :
    Λ (cX e x) = ∑ v, ((x v : ℝ) : ℂ) • Λ (e v) := by
  simp [cX, map_sum, map_smul]
lemma cX_herm (e : ι → Mat I) (he : ∀ v, (e v).IsHermitian) (x : ι → ℝ) :
    (cX e x).IsHermitian := by
  unfold cX Matrix.IsHermitian
  rw [Matrix.conjTranspose_sum]
  apply Finset.sum_congr rfl; intro v _
  rw [Matrix.conjTranspose_smul, (he v).eq]
  simp
lemma cX_ortho (e : ι → Mat I) [DecidableEq ι]
    (hon : ∀ v w, Matrix.trace (e v * e w) = if v = w then 1 else 0) (x y : ι → ℝ) :
    (Matrix.trace (cX e x * cX e y)).re = ∑ v, x v * y v := by
  unfold cX
  rw [trace_expand]
  apply Finset.sum_congr rfl; intro v _
  rw [Finset.sum_eq_single v]
  · simp [hon]
  · intro w _ hw; simp [hon, Ne.symm hw]
  · simp
def gram {m : ℕ} (Λ : Fin m → (Mat I →ₗ[ℂ] Mat J)) (e : ι → Mat I) : Matrix ι ι ℝ :=
  fun v w => ∑ j, (Matrix.trace (Λ j (e v) * Λ j (e w))).re
lemma gram_quad {m : ℕ} (Λ : Fin m → (Mat I →ₗ[ℂ] Mat J)) (e : ι → Mat I) (x y : ι → ℝ) :
    ∑ j, (Matrix.trace (Λ j (cX e x) * Λ j (cX e y))).re = x ⬝ᵥ (gram Λ e *ᵥ y) := by
  have h : ∀ j, (Matrix.trace (Λ j (cX e x) * Λ j (cX e y))).re =
      ∑ v, ∑ w, x v * y w * (Matrix.trace (Λ j (e v) * Λ j (e w))).re := by
    intro j; rw [lin_cX, lin_cX]; exact trace_expand (fun v => Λ j (e v)) (fun w => Λ j (e w)) x y
  simp only [h, gram, dotProduct, Matrix.mulVec, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro v _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro w _
  rw [Finset.sum_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl; intro j _
  ring
lemma gram_herm {m : ℕ} (Λ : Fin m → (Mat I →ₗ[ℂ] Mat J)) (e : ι → Mat I) :
    (gram Λ e).IsHermitian := by
  ext v w
  simp [gram, Matrix.conjTranspose_apply, Matrix.trace_mul_comm (Λ _ (e v))]
lemma gram_psd {m : ℕ} (Λ : Fin m → (Mat I →ₗ[ℂ] Mat J)) (e : ι → Mat I)
    (he : ∀ v, (e v).IsHermitian) (hΛ : ∀ j A, A.IsHermitian → (Λ j A).IsHermitian)
    (x : ι → ℝ) : 0 ≤ x ⬝ᵥ (gram Λ e *ᵥ x) := by
  rw [← gram_quad]
  apply Finset.sum_nonneg; intro j _
  rw [retrace_sq_herm _ (hΛ j _ (cX_herm e he x))]
  positivity
lemma entry_sum_le (Λ : Mat I →ₗ[ℂ] Mat J) (e : ι → Mat I) [DecidableEq ι]
    (he : ∀ v, (e v).IsHermitian)
    (hon : ∀ v w, Matrix.trace (e v * e w) = if v = w then 1 else 0)
    (hΛh : ∀ A, A.IsHermitian → (Λ A).IsHermitian)
    (d : ℝ) (hd : 0 ≤ d)
    (hΛc : ∀ A, A.IsHermitian → (Matrix.trace (Λ A * Λ A)).re ≤ d * (Matrix.trace (A * A)).re)
    (a b : J) : ∑ v, ‖Λ (e v) a b‖ ^ 2 ≤ 2 * d := by
  have entry : ∀ x : ι → ℝ, ‖Λ (cX e x) a b‖ ^ 2 ≤ d * ∑ v, x v ^ 2 := by
    intro x
    have h1 : ‖Λ (cX e x) a b‖ ^ 2 ≤ (Matrix.trace (Λ (cX e x) * Λ (cX e x))).re := by
      rw [retrace_sq_herm _ (hΛh _ (cX_herm e he x))]
      calc ‖Λ (cX e x) a b‖ ^ 2 ≤ ∑ b', ‖Λ (cX e x) a b'‖ ^ 2 :=
            Finset.single_le_sum (f := fun b' => ‖Λ (cX e x) a b'‖ ^ 2) (fun _ _ => by positivity)
              (Finset.mem_univ b)
        _ ≤ ∑ a', ∑ b', ‖Λ (cX e x) a' b'‖ ^ 2 :=
            Finset.single_le_sum (f := fun a' => ∑ b', ‖Λ (cX e x) a' b'‖ ^ 2)
              (fun _ _ => by positivity) (Finset.mem_univ a)
    have h2 := hΛc _ (cX_herm e he x)
    rw [cX_ortho e hon] at h2
    calc _ ≤ _ := h1
      _ ≤ _ := h2
      _ = d * ∑ v, x v ^ 2 := by congr 1; apply Finset.sum_congr rfl; intro v _; ring
  have key : ∀ (x : ι → ℝ) (s : ℝ), s = ∑ v, x v ^ 2 → s ≤ ‖Λ (cX e x) a b‖ → s ≤ d := by
    intro x s hs hle
    have hs0 : 0 ≤ s := by rw [hs]; positivity
    have := entry x
    rw [← hs] at this
    have h3 : s ^ 2 ≤ d * s := le_trans (pow_le_pow_left₀ hs0 hle 2) this
    rcases hs0.lt_or_eq with hpos | hzero
    · nlinarith
    · rw [← hzero]; exact hd
  set c : ι → ℂ := fun v => Λ (e v) a b
  have hentry : ∀ x : ι → ℝ, Λ (cX e x) a b = ∑ v, ((x v : ℝ) : ℂ) * c v := by
    intro x; rw [lin_cX]; simp [Matrix.sum_apply, c]
  have hR : ∑ v, (c v).re ^ 2 ≤ d := by
    apply key (fun v => (c v).re) _ rfl
    calc ∑ v, (c v).re ^ 2 = (Λ (cX e fun v => (c v).re) a b).re := by
          rw [hentry, Complex.re_sum]; apply Finset.sum_congr rfl; intro v _
          rw [Complex.re_ofReal_mul]; ring
      _ ≤ ‖Λ (cX e fun v => (c v).re) a b‖ := Complex.re_le_norm _
  have hI : ∑ v, (c v).im ^ 2 ≤ d := by
    apply key (fun v => (c v).im) _ rfl
    calc ∑ v, (c v).im ^ 2 = (Λ (cX e fun v => (c v).im) a b).im := by
          rw [hentry, Complex.im_sum]; apply Finset.sum_congr rfl; intro v _
          rw [Complex.im_ofReal_mul]; ring
      _ ≤ ‖Λ (cX e fun v => (c v).im) a b‖ := Complex.im_le_norm _
  calc ∑ v, ‖Λ (e v) a b‖ ^ 2 = ∑ v, ((c v).re ^ 2 + (c v).im ^ 2) := by
        apply Finset.sum_congr rfl; intro v _
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
    _ = ∑ v, (c v).re ^ 2 + ∑ v, (c v).im ^ 2 := Finset.sum_add_distrib
    _ ≤ 2 * d := by linarith
lemma gram_trace_le {m : ℕ} (Λ : Fin m → (Mat I →ₗ[ℂ] Mat J)) (e : ι → Mat I) [DecidableEq ι]
    (he : ∀ v, (e v).IsHermitian)
    (hon : ∀ v w, Matrix.trace (e v * e w) = if v = w then 1 else 0)
    (hΛh : ∀ j A, A.IsHermitian → (Λ j A).IsHermitian)
    (d : ℝ) (hd : 0 ≤ d)
    (hΛc : ∀ j A, A.IsHermitian → (Matrix.trace (Λ j A * Λ j A)).re ≤ d * (Matrix.trace (A * A)).re) :
    ∑ v, gram Λ e v v ≤ m * (2 * d * (Fintype.card J : ℝ) ^ 2) := by
  unfold gram
  rw [Finset.sum_comm]
  calc ∑ j, ∑ v, (Matrix.trace (Λ j (e v) * Λ j (e v))).re
      = ∑ j : Fin m, ∑ a : J, ∑ b : J, ∑ v, ‖Λ j (e v) a b‖ ^ 2 := by
        apply Finset.sum_congr rfl; intro j _
        simp only [retrace_sq_herm _ (hΛh j _ (he _))]
        rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro a _
        rw [Finset.sum_comm]
    _ ≤ ∑ j : Fin m, ∑ a : J, ∑ b : J, 2 * d := by
        gcongr with j _ a _ b _
        exact entry_sum_le (Λ j) e he hon (hΛh j) d hd (hΛc j) a b
    _ = m * (2 * d * (Fintype.card J : ℝ) ^ 2) := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
end gram
end LBF
namespace LBF
section cx2
variable {I ι : Type} [Fintype I] [DecidableEq I] [Fintype ι]
lemma cX_ortho_c (e : ι → Mat I) [DecidableEq ι]
    (hon : ∀ v w, Matrix.trace (e v * e w) = if v = w then 1 else 0) (x y : ι → ℝ) :
    Matrix.trace (cX e x * cX e y) = ((∑ v, x v * y v : ℝ) : ℂ) := by
  unfold cX
  rw [Finset.sum_mul]; simp_rw [Finset.mul_sum]
  simp only [Matrix.trace_sum, Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul, hon,
    smul_eq_mul]
  push_cast
  simp [mul_comm]
lemma cX_sum (e : ι → Mat I) {K : Type} [Fintype K] (a : K → ℝ) (x : K → ι → ℝ) :
    ∑ k, ((a k : ℝ) : ℂ) • cX e (x k) = cX e (∑ k, a k • x k) := by
  unfold cX
  simp_rw [Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro v _
  rw [← Finset.sum_smul]
  congr 1
  simp [Finset.sum_apply]
lemma cX_smul (e : ι → Mat I) (c : ℝ) (x : ι → ℝ) : cX e (c • x) = (c : ℂ) • cX e x := by
  unfold cX
  rw [Finset.smul_sum]
  apply Finset.sum_congr rfl; intro v _
  rw [smul_smul]; simp
lemma cX_zero (e : ι → Mat I) : cX e 0 = 0 := by
  unfold cX; simp
lemma cX_trace (e : ι → Mat I) (htr : ∀ v, Matrix.trace (e v) = 0) (x : ι → ℝ) :
    Matrix.trace (cX e x) = 0 := by
  unfold cX; simp [Matrix.trace_sum, htr]
lemma quad_smul (X : Mat I) (c : ℝ) (v : I → ℂ) :
    (star v ⬝ᵥ (((c : ℂ) • X) *ᵥ v)).re = c * (star v ⬝ᵥ (X *ᵥ v)).re := by
  rw [Matrix.smul_mulVec, dotProduct_smul]
  simp [Complex.smul_re]
end cx2
end LBF
namespace LBF
def sgn (b : Bool) : ℝ := if b then 1 else -1
lemma sgn_sq (b : Bool) : sgn b * sgn b = 1 := by cases b <;> simp [sgn]
lemma mgf_bound {L : Type} [Fintype L] [DecidableEq L] (c : L → ℝ) :
    ∑ z : L → Bool, ∑ z' : L → Bool, Real.exp (∑ k, c k * sgn (z k) * sgn (z' k)) ≤
      ((2 : ℝ) ^ Fintype.card L) ^ 2 * Real.exp ((∑ k, c k ^ 2) / 2) := by
  have h1 : ∑ z : L → Bool, ∑ z' : L → Bool, Real.exp (∑ k, c k * sgn (z k) * sgn (z' k)) =
      ∏ k, ∑ p : Bool × Bool, Real.exp (c k * sgn p.1 * sgn p.2) := by
    rw [Fintype.prod_sum]
    rw [← Fintype.sum_prod_type']
    rw [← (Equiv.arrowProdEquivProdArrow L (fun _ => Bool) (fun _ => Bool)).symm.sum_comp]
    apply Finset.sum_congr rfl; intro p _
    rw [Real.exp_sum]
    rfl
  have h2 : ∀ k, ∑ p : Bool × Bool, Real.exp (c k * sgn p.1 * sgn p.2) ≤ 4 * Real.exp (c k ^ 2 / 2) := by
    intro k
    have hc := Real.cosh_le_exp_half_sq (c k)
    rw [Real.cosh_eq] at hc
    simp only [Fintype.sum_prod_type, Fintype.univ_bool, Finset.mem_singleton, Bool.true_eq_false,
      not_false_eq_true, Finset.sum_insert, Finset.sum_singleton, sgn]
    norm_num
    have : Real.exp (-c k) = Real.exp (- c k) := rfl
    linarith
  rw [h1]
  calc ∏ k, ∑ p : Bool × Bool, Real.exp (c k * sgn p.1 * sgn p.2)
      ≤ ∏ k, (4 * Real.exp (c k ^ 2 / 2)) :=
        Finset.prod_le_prod (fun k _ => Finset.sum_nonneg (fun _ _ => (Real.exp_pos _).le))
          (fun k _ => h2 k)
    _ = ((2 : ℝ) ^ Fintype.card L) ^ 2 * Real.exp ((∑ k, c k ^ 2) / 2) := by
        rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.sum_div, Real.exp_sum]
        rw [Finset.card_univ, ← pow_mul, mul_comm (Fintype.card L) 2, pow_mul]
        norm_num
lemma trace_mul_psd_nonneg {J : Type} [Fintype J] [DecidableEq J] (A B : Mat J)
    (hA : A.PosSemidef) (hB : B.PosSemidef) : 0 ≤ (Matrix.trace (A * B)).re := by
  set U : Mat J := (hA.1.eigenvectorUnitary : Mat J)
  have hAf : A = U * Matrix.diagonal (fun i => ((hA.1.eigenvalues i : ℝ) : ℂ)) * star U := by
    conv_lhs => rw [hA.1.spectral_theorem]
    simp [Unitary.conjStarAlgAut_apply]
    rfl
  have hC : (star U * B * U).PosSemidef := by
    have := hB.conjTranspose_mul_mul_same U
    simpa [Matrix.star_eq_conjTranspose] using this
  rw [hAf, show U * Matrix.diagonal (fun i => ((hA.1.eigenvalues i : ℝ) : ℂ)) * star U * B =
      U * (Matrix.diagonal (fun i => ((hA.1.eigenvalues i : ℝ) : ℂ)) * (star U * B)) by
      simp only [Matrix.mul_assoc], Matrix.trace_mul_comm, Matrix.mul_assoc,
      Matrix.trace_mul_comm (Matrix.diagonal _)]
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_diagonal, Complex.re_sum]
  apply Finset.sum_nonneg; intro i _
  have h1 : 0 ≤ (star U * B * U) i i := hC.diag_nonneg
  have h2 := hA.eigenvalues_nonneg i
  rw [Complex.re_mul_ofReal]
  exact mul_nonneg (Complex.nonneg_iff.mp h1).1 h2
end LBF
namespace LBF
section eig
variable {ι K : Type} [Fintype ι] [Fintype K]
lemma ortho_expand [DecidableEq K] (u : K → ι → ℝ)
    (hu : ∀ k k', u k ⬝ᵥ u k' = if k = k' then 1 else 0) (a b : K → ℝ) :
    (∑ k, a k • u k) ⬝ᵥ (∑ k, b k • u k) = ∑ k, a k * b k := by
  simp only [sum_dotProduct, dotProduct_sum, smul_dotProduct, dotProduct_smul, hu, smul_eq_mul]
  simp [mul_comm]
lemma eig_quad [DecidableEq K] (G : Matrix ι ι ℝ) (u : K → ι → ℝ) (μ : K → ℝ)
    (hu : ∀ k k', u k ⬝ᵥ u k' = if k = k' then 1 else 0) (hG : ∀ k, G *ᵥ u k = μ k • u k)
    (a b : K → ℝ) :
    (∑ k, a k • u k) ⬝ᵥ (G *ᵥ ∑ k, b k • u k) = ∑ k, μ k * a k * b k := by
  have : G *ᵥ ∑ k, b k • u k = ∑ k, (μ k * b k) • u k := by
    rw [Matrix.mulVec_sum]
    apply Finset.sum_congr rfl; intro k _
    rw [Matrix.mulVec_smul, hG, smul_smul, mul_comm]
  rw [this, ortho_expand u hu]
  apply Finset.sum_congr rfl; intro k _; ring
variable [DecidableEq ι]
lemma eig_orth (G : Matrix ι ι ℝ) (hG : G.IsHermitian) (k k' : ι) :
    (⇑(hG.eigenvectorBasis k) : ι → ℝ) ⬝ᵥ ⇑(hG.eigenvectorBasis k') = if k = k' then 1 else 0 := by
  have h := (orthonormal_iff_ite.mp (hG.eigenvectorBasis.orthonormal)) k k'
  rw [EuclideanSpace.inner_eq_star_dotProduct] at h
  rw [dotProduct_comm]
  simpa using h
lemma eig_vec (G : Matrix ι ι ℝ) (hG : G.IsHermitian) (k : ι) :
    G *ᵥ ⇑(hG.eigenvectorBasis k) = hG.eigenvalues k • ⇑(hG.eigenvectorBasis k) :=
  hG.mulVec_eigenvectorBasis k
lemma eig_sum (G : Matrix ι ι ℝ) (hG : G.IsHermitian) :
    ∑ k, hG.eigenvalues k = ∑ v, G v v := by
  have := hG.trace_eq_sum_eigenvalues
  simp only [Matrix.trace, Matrix.diag] at this
  rw [this]; simp
lemma eig_nonneg (G : Matrix ι ι ℝ) (hG : G.IsHermitian)
    (hpsd : ∀ x : ι → ℝ, 0 ≤ x ⬝ᵥ (G *ᵥ x)) (k : ι) : 0 ≤ hG.eigenvalues k := by
  have h := hpsd ⇑(hG.eigenvectorBasis k)
  rw [eig_vec, dotProduct_smul, eig_orth] at h
  simpa using h
lemma light_count (μ : ι → ℝ) (hμ : ∀ k, 0 ≤ μ k) :
    (Fintype.card ι : ℝ) ≤
      2 * ((Finset.univ.filter fun k => μ k ≤ 2 * (∑ k, μ k) / Fintype.card ι).card : ℝ) := by
  set T := ∑ k, μ k
  set D : ℝ := (Fintype.card ι : ℝ)
  set H := Finset.univ.filter fun k => ¬ μ k ≤ 2 * T / D
  have hsplit := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset ι)) (fun k => μ k ≤ 2 * T / D)
  have hT0 : 0 ≤ T := Finset.sum_nonneg (fun k _ => hμ k)
  have hHle : (H.card : ℝ) * (2 * T / D) ≤ T := by
    calc (H.card : ℝ) * (2 * T / D) = ∑ k ∈ H, 2 * T / D := by simp
      _ ≤ ∑ k ∈ H, μ k := Finset.sum_le_sum (fun k hk => by
          simp only [H, Finset.mem_filter] at hk; linarith [hk.2])
      _ ≤ T := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun k _ _ => hμ k)
  have hH2 : 2 * (H.card : ℝ) ≤ D := by
    rcases eq_or_lt_of_le hT0 with h0 | hpos
    · 
      have : H = ∅ := by
        apply Finset.eq_empty_of_forall_notMem
        intro k hk
        simp only [H, Finset.mem_filter, not_le] at hk
        have hk2 := hk.2
        rw [← h0] at hk2
        simp at hk2
        have : μ k ≤ T := Finset.single_le_sum (fun k _ => hμ k) (Finset.mem_univ k)
        linarith
      rw [this]; simp [D]
    · have hDpos : 0 < D := by
        have hne : Nonempty ι := by
          by_contra hne
          rw [not_nonempty_iff] at hne
          simp [T] at hpos
        have : 0 < Fintype.card ι := Fintype.card_pos
        simp only [D]; exact_mod_cast this
      rw [mul_div_assoc', ← mul_assoc, mul_comm (H.card : ℝ) 2] at hHle
      rw [div_le_iff₀ hDpos] at hHle
      nlinarith
  have : ((Finset.univ.filter fun k => μ k ≤ 2 * T / D).card : ℝ) + H.card = D := by
    simp only [D]; exact_mod_cast hsplit
  linarith
end eig
end LBF
namespace LBF
lemma numeric_y (d D ℓ T m r ε : ℝ) (hd : 2 ≤ d) (hD : D = d ^ 2 - 1) (hℓ : D ≤ 2 * ℓ)
    (hT0 : 0 ≤ T) (hT : T ≤ m * (2 * d * r ^ 2)) (hr : 0 < r) (hε : 0 < ε)
    (hm : m < 1 / 100000 * d ^ 3 / (r ^ 2 * ε ^ 2)) :
    ℓ * ((12 * Real.sqrt d * ε / ℓ) ^ 2 * (2 * T / D)) ^ 2 / 2 ≤ 1 / 1000 := by
  have hd0 : 0 < d := by linarith
  have hD34 : 3 / 4 * d ^ 2 ≤ D := by rw [hD]; nlinarith
  have hDpos : 0 < D := by nlinarith
  have hℓpos : 0 < ℓ := by linarith
  have hk : (12 * Real.sqrt d * ε / ℓ) ^ 2 = 144 * d * ε ^ 2 / ℓ ^ 2 := by
    rw [div_pow, mul_pow, mul_pow, Real.sq_sqrt hd0.le]; ring
  rw [hk]
  have hexpr : ℓ * (144 * d * ε ^ 2 / ℓ ^ 2 * (2 * T / D)) ^ 2 / 2 =
      41472 * d ^ 2 * (T * ε ^ 2) ^ 2 / (ℓ ^ 3 * D ^ 2) := by
    field_simp; ring
  rw [hexpr, div_le_iff₀ (by positivity)]
  have ha : m * r ^ 2 * ε ^ 2 < d ^ 3 / 100000 := by
    have h2 : 0 < r ^ 2 * ε ^ 2 := by positivity
    rw [lt_div_iff₀ h2] at hm
    nlinarith
  have hTe : T * ε ^ 2 ≤ d ^ 4 / 50000 := by
    have h1 : T * ε ^ 2 ≤ m * (2 * d * r ^ 2) * ε ^ 2 :=
      mul_le_mul_of_nonneg_right hT (by positivity)
    have h2 : m * (2 * d * r ^ 2) * ε ^ 2 = 2 * d * (m * r ^ 2 * ε ^ 2) := by ring
    have h3 : 2 * d * (m * r ^ 2 * ε ^ 2) ≤ 2 * d * (d ^ 3 / 100000) :=
      mul_le_mul_of_nonneg_left ha.le (by positivity)
    nlinarith
  have hTe2 : (T * ε ^ 2) ^ 2 ≤ (d ^ 4 / 50000) ^ 2 :=
    pow_le_pow_left₀ (by positivity) hTe 2
  have hden : (3 / 4 * d ^ 2) ^ 5 / 8 ≤ ℓ ^ 3 * D ^ 2 := by
    have h1 : (D / 2) ^ 3 ≤ ℓ ^ 3 := pow_le_pow_left₀ (by positivity) (by linarith) 3
    have h2 : (3 / 4 * d ^ 2) ^ 5 ≤ D ^ 5 := pow_le_pow_left₀ (by positivity) hD34 5
    have h3 : (D / 2) ^ 3 * D ^ 2 ≤ ℓ ^ 3 * D ^ 2 :=
      mul_le_mul_of_nonneg_right h1 (by positivity)
    have h4 : (D / 2) ^ 3 * D ^ 2 = D ^ 5 / 8 := by ring
    linarith
  have hL : 41472 * d ^ 2 * (T * ε ^ 2) ^ 2 ≤ 41472 * d ^ 2 * (d ^ 4 / 50000) ^ 2 :=
    mul_le_mul_of_nonneg_left hTe2 (by positivity)
  have hc1 : 41472 * d ^ 2 * (d ^ 4 / 50000) ^ 2 = (41472 / 2500000000) * d ^ 10 := by ring
  have hc2 : 1 / 1000 * ((3 / 4 * d ^ 2) ^ 5 / 8) = (243 / 1024 / 8000) * d ^ 10 := by ring
  have hd10 : 0 ≤ d ^ 10 := by positivity
  have : (41472 / 2500000000 : ℝ) * d ^ 10 ≤ (243 / 1024 / 8000) * d ^ 10 :=
    mul_le_mul_of_nonneg_right (by norm_num) hd10
  nlinarith
lemma numeric_state (d D ℓ ε : ℝ) (hd : 2 ≤ d) (hD : D = d ^ 2 - 1) (hℓ : D ≤ 2 * ℓ)
    (hε : 0 < ε) (hε1 : ε ≤ 1 / 400) :
    12 * Real.sqrt d * (12 * Real.sqrt d * ε / ℓ) ≤ d⁻¹ := by
  have hd0 : 0 < d := by linarith
  have hDpos : 0 < D := by rw [hD]; nlinarith
  have hℓpos : 0 < ℓ := by linarith
  have h : 12 * Real.sqrt d * (12 * Real.sqrt d * ε / ℓ) = 144 * d * ε / ℓ := by
    have := Real.mul_self_sqrt hd0.le
    field_simp; nlinarith
  rw [h, div_le_iff₀ hℓpos, inv_mul_eq_div, le_div_iff₀ hd0]
  nlinarith
lemma numeric_far (d ℓ ε N : ℝ) (hd : 0 < d) (hℓ : 0 < ℓ) (hε : 0 < ε)
    (h : (12 * Real.sqrt d * ε / ℓ) ^ 2 * ℓ ≤ 12 * Real.sqrt d * (12 * Real.sqrt d * ε / ℓ) * N) :
    ε ≤ N := by
  have hs : 0 < Real.sqrt d := Real.sqrt_pos.mpr hd
  set κ := 12 * Real.sqrt d * ε / ℓ with hκ
  have hκpos : 0 < κ := by positivity
  have h1 : κ ^ 2 * ℓ = 12 * Real.sqrt d * κ * ε := by
    rw [hκ]; field_simp
  rw [h1] at h
  have hpos : 0 < 12 * Real.sqrt d * κ := by positivity
  exact le_of_mul_le_mul_left h hpos
lemma numeric_final (y A B : ℝ) (hy0 : 0 ≤ y) (hy : y ≤ 1 / 1000)
    (hA : 2997 / 10000 ≤ A) (hAB : A ^ 2 ≤ Real.exp y + 2 / 1000 - 1) : False := by
  have h1 : |Real.exp y - 1| ≤ 2 * |y| := Real.abs_exp_sub_one_le (by rw [abs_of_nonneg hy0]; linarith)
  rw [abs_of_nonneg hy0] at h1
  have h2 := (abs_le.mp h1).2
  have h3 : (2997 / 10000 : ℝ) ^ 2 ≤ A ^ 2 := pow_le_pow_left₀ (by norm_num) hA 2
  nlinarith
end LBF
namespace LBF
def pe (n : ℕ) (v : {v : Label n // v ≠ 0}) : Mat (Bits n) :=
  (((Real.sqrt ((2 : ℝ) ^ n))⁻¹ : ℝ) : ℂ) • pauli v.1
lemma pe_herm (n : ℕ) (hn : 1 ≤ n) (v : {v : Label n // v ≠ 0}) : (pe n v).IsHermitian := by
  have h := ((pauli_coordinates n hn).1 v.1).1
  unfold pe
  unfold Matrix.IsHermitian
  rw [Matrix.conjTranspose_smul, h.eq]
  simp
lemma pe_ortho (n : ℕ) (hn : 1 ≤ n) (v w : {v : Label n // v ≠ 0}) :
    Matrix.trace (pe n v * pe n w) = if v = w then 1 else 0 := by
  have h := (pauli_coordinates n hn).2.2.1 v.1 w.1
  unfold pe
  rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul, Matrix.trace_smul, h]
  have hs : Real.sqrt ((2 : ℝ) ^ n) * Real.sqrt ((2 : ℝ) ^ n) = (2 : ℝ) ^ n :=
    Real.mul_self_sqrt (by positivity)
  have hs0 : Real.sqrt ((2 : ℝ) ^ n) ≠ 0 := by positivity
  by_cases hvw : v = w
  · rw [if_pos (congrArg Subtype.val hvw), if_pos hvw]
    simp only [smul_eq_mul]
    have : ((Real.sqrt ((2 : ℝ) ^ n))⁻¹ : ℂ) * ((Real.sqrt ((2 : ℝ) ^ n))⁻¹ : ℂ) * (2 : ℂ) ^ n = 1 := by
      have hc : ((Real.sqrt ((2:ℝ)^n) : ℂ)) * (Real.sqrt ((2:ℝ)^n) : ℂ) = (2:ℂ)^n := by
        exact_mod_cast hs
      have hc0 : (Real.sqrt ((2:ℝ)^n) : ℂ) ≠ 0 := by exact_mod_cast hs0
      rw [← hc]
      field_simp
    push_cast
    rw [← this]; ring
  · have : v.1 ≠ w.1 := fun h' => hvw (Subtype.ext h')
    rw [if_neg this, if_neg hvw]
    simp
lemma pe_trace (n : ℕ) (hn : 1 ≤ n) (v : {v : Label n // v ≠ 0}) :
    Matrix.trace (pe n v) = 0 := by
  have h := (pauli_coordinates n hn).2.2.1 v.1 0
  have h0 := (UB.pauli_mul v.1 v.1).1
  rw [h0, Matrix.mul_one, if_neg v.2] at h
  unfold pe
  rw [Matrix.trace_smul, h, smul_zero]
lemma card_bits (n : ℕ) : (Fintype.card (Bits n) : ℝ) = (2 : ℝ) ^ n := by
  simp [Bits]
lemma card_iota (n : ℕ) :
    (Fintype.card {v : Label n // v ≠ 0} : ℝ) = ((2 : ℝ) ^ n) ^ 2 - 1 := by
  rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq]
  have hL : Fintype.card (Label n) = (2 ^ n) ^ 2 := by
    simp [Label, Binary, F₂, sq]
  rw [hL]
  have : 1 ≤ (2 ^ n) ^ 2 := Nat.one_le_pow _ _ (by positivity)
  push_cast [Nat.cast_sub this]
  ring
end LBF
namespace LBF
section whiten
variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
lemma whiten_contr (Φ : Mat I →ₗ[ℂ] Mat J) (hΦ : WildeQIT.EntBreaking.IsQuantumChannel Φ)
    (d : ℝ) (hd : 0 < d) (σ : Mat I) (hσ : σ = ((d : ℂ))⁻¹ • (1 : Mat I))
    (b : Mat J) (hb : b.PosDef) (hbS : b * b * b * b * Φ σ = 1)
    (A : Mat I) (hA : A.IsHermitian) :
    (Matrix.trace (b * Φ A * b * (b * Φ A * b))).re ≤ d * (Matrix.trace (A * A)).re := by
  set c : ℝ := d ^ (-(1/4 : ℝ)) with hc
  have hcpos : 0 < c := Real.rpow_pos_of_pos hd _
  have hc4 : c * c * c * c * d = 1 := rpow_quarter_id d hd
  have hb' : ((c : ℂ) • b).PosDef := hb.smul (by exact_mod_cast hcpos)
  have h1 : (1 : Mat I) = (d : ℂ) • σ := by
    rw [hσ, smul_smul, mul_inv_cancel₀ (by exact_mod_cast hd.ne'), one_smul]
  have hbF : (c : ℂ) • b * ((c : ℂ) • b) * ((c : ℂ) • b) * ((c : ℂ) • b) * Φ 1 = 1 := by
    rw [h1, map_smul]
    simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    rw [hbS]
    have : (c : ℂ) * (c : ℂ) * (c : ℂ) * (c : ℂ) * (d : ℂ) = 1 := by exact_mod_cast hc4
    rw [show (d : ℂ) * ((c : ℂ) * ((c : ℂ) * ((c : ℂ) * (c : ℂ)))) = 1 by rw [← this]; ring,
      one_smul]
  have h := Tools.channel_whitened_contraction Φ hΦ _ hb' hbF A hA
  have heq : (c : ℂ) • b * Φ A * ((c : ℂ) • b) * ((c : ℂ) • b * Φ A * ((c : ℂ) • b)) =
      ((c ^ 4 : ℝ) : ℂ) • (b * Φ A * b * (b * Φ A * b)) := by
    simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    push_cast; ring_nf
  rw [heq, Matrix.trace_smul, smul_eq_mul, Complex.re_ofReal_mul] at h
  have hc4' : c ^ 4 = d⁻¹ := by
    field_simp; rw [← hc4]; ring
  rw [hc4'] at h
  rw [inv_mul_le_iff₀ hd] at h
  exact h
lemma F_eq (Φ : Mat I →ₗ[ℂ] Mat J) (hΦ : WildeQIT.EntBreaking.IsQuantumChannel Φ)
    (b : Mat J) (σ : Mat I) (hbS : b * b * b * b * Φ σ = 1) (hσ1 : Matrix.trace σ = 1)
    (X Y : Mat I) (hX : Matrix.trace X = 0) (hY : Matrix.trace Y = 0) :
    (Matrix.trace (b * Φ (σ + X) * b * (b * Φ (σ + Y) * b))).re =
      1 + (Matrix.trace (b * Φ X * b * (b * Φ Y * b))).re := by
  have htp : ∀ Z, Matrix.trace (Φ Z) = Matrix.trace Z := hΦ.2
  rw [map_add, map_add]
  simp only [Matrix.mul_add, Matrix.add_mul, Matrix.trace_add]
  rw [trace_whiten_left b _ _ hbS, trace_whiten_left b _ _ hbS, trace_whiten_right b _ _ hbS,
    htp, htp, htp, hσ1, hX, hY]
  simp
lemma F_nonneg (Φ : Mat I →ₗ[ℂ] Mat J) (hΦ : WildeQIT.EntBreaking.IsQuantumChannel Φ)
    (b : Mat J) (hb : b.IsHermitian) (ρ ρ' : Mat I) (hρ : ρ.PosSemidef) (hρ' : ρ'.PosSemidef) :
    0 ≤ (Matrix.trace (b * Φ ρ * b * (b * Φ ρ' * b))).re := by
  have h1 : (b * Φ ρ * b).PosSemidef := by
    have := (channel_psd Φ hΦ ρ hρ).conjTranspose_mul_mul_same b
    rwa [hb.eq] at this
  have h2 : (b * Φ ρ' * b).PosSemidef := by
    have := (channel_psd Φ hΦ ρ' hρ').conjTranspose_mul_mul_same b
    rwa [hb.eq] at this
  exact trace_mul_psd_nonneg _ _ h1 h2
end whiten
end LBF
namespace LBF
lemma ind_sum {Z : Type} [Fintype Z] (p : Z → Prop) [DecidablePred p] :
    ∑ z, (if p z then (0 : ℝ) else 1) = ((Finset.univ.filter fun z => ¬ p z).card : ℝ) := by
  rw [Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_filter]
  apply Finset.sum_congr rfl; intro z _
  split_ifs <;> simp_all
lemma ind_sum' {Z : Type} [Fintype Z] (p : Z → Prop) [DecidablePred p] :
    ∑ z, (if p z then (1 : ℝ) else 0) = ((Finset.univ.filter fun z => p z).card : ℝ) := by
  rw [Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_filter]
  simp
section core
variable {I J ι : Type} [Fintype I] [DecidableEq I] [Nonempty I] [Fintype J] [DecidableEq J]
  [Nonempty J] [Fintype ι] [DecidableEq ι]
theorem core (e : ι → Mat I) (he : ∀ v, (e v).IsHermitian)
    (hon : ∀ v w, Matrix.trace (e v * e w) = if v = w then 1 else 0)
    (htr : ∀ v, Matrix.trace (e v) = 0)
    (hd : 2 ≤ (Fintype.card I : ℝ))
    (hD : (Fintype.card ι : ℝ) = (Fintype.card I : ℝ) ^ 2 - 1)
    (σ : Mat I) (hσ : σ = (((Fintype.card I : ℝ) : ℂ))⁻¹ • (1 : Mat I))
    (ε : ℝ) (hε : 0 < ε) (hε1 : ε ≤ 1 / 400) (m : ℕ) (P : Protocol I J m)
    (hP : ∀ j, (P.encoder j σ).PosDef)
    (hm : (m : ℝ) < 1 / 100000 * (Fintype.card I : ℝ) ^ 3 /
      ((Fintype.card J : ℝ) ^ 2 * ε ^ 2)) :
    ∃ ρ : Mat I, IsState ρ ∧ ε ≤ WildeQIT.traceNorm (ρ - σ) ∧
      acceptance P σ - 3 / 10 < acceptance P ρ := by
  classical
  set d : ℝ := (Fintype.card I : ℝ) with hdd
  have hd0 : 0 < d := by linarith
  have hσS : IsState σ := by
    constructor
    · rw [hσ]
      exact Matrix.PosSemidef.one.smul (by
        rw [← Complex.ofReal_inv]; exact Complex.zero_le_real.mpr (inv_nonneg.mpr hd0.le))
    · rw [hσ, Matrix.trace_smul, Matrix.trace_one, smul_eq_mul, hdd]
      have : (Fintype.card I : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
      push_cast
      field_simp
  choose b hb hbS using fun j => exists_inv_fourth_root (P.encoder j σ) (hP j)
  let Λ : Fin m → (Mat I →ₗ[ℂ] Mat J) := fun j =>
    (LinearMap.mulLeft ℂ (b j)).comp ((LinearMap.mulRight ℂ (b j)).comp (P.encoder j))
  have hΛ : ∀ j A, Λ j A = b j * P.encoder j A * b j := by
    intro j A
    simp only [Λ, LinearMap.comp_apply, LinearMap.mulLeft_apply, LinearMap.mulRight_apply,
      Matrix.mul_assoc]
  have hΛh : ∀ j A, A.IsHermitian → (Λ j A).IsHermitian := by
    intro j A hA
    rw [hΛ]
    have h1 := channel_herm _ (P.channel j) A hA
    unfold Matrix.IsHermitian
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, h1.eq, (hb j).1.eq, Matrix.mul_assoc]
  have hΛc : ∀ j A, A.IsHermitian →
      (Matrix.trace (Λ j A * Λ j A)).re ≤ d * (Matrix.trace (A * A)).re := by
    intro j A hA
    rw [hΛ]
    exact whiten_contr _ (P.channel j) d hd0 σ hσ (b j) (hb j) (hbS j) A hA
  set G := gram Λ e with hGdef
  have hG : G.IsHermitian := gram_herm Λ e
  set μ : ι → ℝ := hG.eigenvalues with hμdef
  set u : ι → ι → ℝ := fun k => ⇑(hG.eigenvectorBasis k) with hudef
  have hu : ∀ k k', u k ⬝ᵥ u k' = if k = k' then 1 else 0 := fun k k' => eig_orth G hG k k'
  have hGu : ∀ k, G *ᵥ u k = μ k • u k := fun k => eig_vec G hG k
  have hμ0 : ∀ k, 0 ≤ μ k := fun k => eig_nonneg G hG (gram_psd Λ e he hΛh) k
  set T : ℝ := ∑ k, μ k with hT
  have hTle : T ≤ m * (2 * d * (Fintype.card J : ℝ) ^ 2) := by
    rw [hT, hμdef, eig_sum G hG, hGdef]
    exact gram_trace_le Λ e he hon hΛh d hd0.le hΛc
  have hT0 : 0 ≤ T := Finset.sum_nonneg (fun k _ => hμ0 k)
  set θ : ℝ := 2 * T / (Fintype.card ι : ℝ) with hθ
  let Lt := {k : ι // μ k ≤ θ}
  set ℓ : ℝ := (Fintype.card Lt : ℝ) with hℓ
  have hℓD : (Fintype.card ι : ℝ) ≤ 2 * ℓ := by
    have := light_count μ hμ0
    rw [hℓ, Fintype.card_subtype]
    exact this
  have hℓpos : 0 < ℓ := by nlinarith
  set κ : ℝ := 12 * Real.sqrt d * ε / ℓ with hκ
  have hsd : 0 < Real.sqrt d := Real.sqrt_pos.mpr hd0
  have hκpos : 0 < κ := by positivity
  have hu' : ∀ k k' : Lt, u k.1 ⬝ᵥ u k'.1 = if k = k' then 1 else 0 := by
    intro k k'
    rw [hu]
    by_cases h : k = k'
    · rw [if_pos (congrArg Subtype.val h), if_pos h]
    · have : k.1 ≠ k'.1 := fun h' => h (Subtype.ext h')
      rw [if_neg this, if_neg h]
  let w : (Lt → Bool) → ι → ℝ := fun z => ∑ k, sgn (z k) • u k.1
  let good : (Lt → Bool) → Prop := fun z => ∀ v : I → ℂ,
    |(star v ⬝ᵥ (cX e (w z) *ᵥ v)).re| ≤ 12 * Real.sqrt d * (star v ⬝ᵥ v).re
  let xz : (Lt → Bool) → ι → ℝ := fun z => if good z then κ • w z else 0
  let ρ : (Lt → Bool) → Mat I := fun z => σ + cX e (xz z)
  have hbad : ((Finset.univ.filter fun z : Lt → Bool => ¬ good z).card : ℝ) ≤
      (2 : ℝ) ^ Fintype.card Lt / 1000 := by
    have hV : ∀ k : Lt, (cX e (u k.1)).IsHermitian := fun k => cX_herm e he _
    have hON : ∀ i k : Lt, Matrix.trace (cX e (u i.1) * cX e (u k.1)) = if i = k then 1 else 0 := by
      intro i k
      rw [cX_ortho_c e hon]
      have := hu' i k
      simp only [dotProduct] at this
      rw [this]
      split_ifs <;> simp
    have hR := Tools.rademacher_matrix_bound (fun k : Lt => cX e (u k.1)) hV hON
    refine le_trans ?_ hR
    have hsub : (Finset.univ.filter fun z : Lt → Bool => ¬ good z) ⊆
        (Finset.univ.filter fun z : Lt → Bool => ∃ v : I → ℂ,
          12 * Real.sqrt (Fintype.card I) * (star v ⬝ᵥ v).re <
            |(star v ⬝ᵥ ((∑ i, (if z i then (1 : ℂ) else -1) • cX e (u i.1)) *ᵥ v)).re|) := by
      intro z hz
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢
      simp only [good, not_forall, not_le] at hz
      obtain ⟨v, hv⟩ := hz
      refine ⟨v, ?_⟩
      have hM : (∑ i, (if z i then (1 : ℂ) else -1) • cX e (u i.1)) = cX e (w z) := by
        show _ = cX e (∑ k, sgn (z k) • u k.1)
        rw [← cX_sum e (fun k => sgn (z k)) (fun k => u k.1)]
        apply Finset.sum_congr rfl; intro i _
        cases z i <;> simp [sgn]
      rw [hM]; exact hv
    exact_mod_cast Finset.card_le_card hsub
  have hρbad : ∀ z, ¬ good z → ρ z = σ := by
    intro z hz
    simp only [ρ, xz, if_neg hz, cX_zero, add_zero]
  have hww : ∀ z, w z ⬝ᵥ w z = ℓ := by
    intro z
    rw [ortho_expand (fun k : Lt => u k.1) hu' (fun k => sgn (z k)) (fun k => sgn (z k))]
    simp only [sgn_sq, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
    rw [hℓ]
  have hgoodfacts : ∀ z, good z → IsState (ρ z) ∧ ε ≤ WildeQIT.traceNorm (ρ z - σ) := by
    intro z hz
    have hxz : xz z = κ • w z := by simp only [xz, if_pos hz]
    have hX : cX e (xz z) = (κ : ℂ) • cX e (w z) := by rw [hxz, cX_smul]
    have hXh : (cX e (xz z)).IsHermitian := cX_herm e he _
    obtain ⟨_, _, _, h4⟩ := Tools.hermitian_norm_facts (cX e (xz z)) hXh
    have hq : ∀ v : I → ℂ, |(star v ⬝ᵥ (cX e (xz z) *ᵥ v)).re| ≤
        (12 * Real.sqrt d * κ) * (star v ⬝ᵥ v).re := by
      intro v
      rw [hX, quad_smul, abs_mul, abs_of_pos hκpos]
      calc κ * |(star v ⬝ᵥ (cX e (w z) *ᵥ v)).re|
          ≤ κ * (12 * Real.sqrt d * (star v ⬝ᵥ v).re) := mul_le_mul_of_nonneg_left (hz v) hκpos.le
        _ = (12 * Real.sqrt d * κ) * (star v ⬝ᵥ v).re := by ring
    obtain ⟨_, hhs, hpsd⟩ := h4 _ hq
    have hhsX : hsSq (cX e (xz z)) = κ ^ 2 * ℓ := by
      unfold hsSq
      rw [hXh.eq, cX_ortho_c e hon, Complex.ofReal_re]
      have : ∑ v, xz z v * xz z v = κ ^ 2 * (w z ⬝ᵥ w z) := by
        rw [hxz]; simp only [Pi.smul_apply, smul_eq_mul, dotProduct, Finset.mul_sum]
        apply Finset.sum_congr rfl; intro v _; ring
      rw [this, hww]
    have hdiff : ρ z - σ = cX e (xz z) := by simp only [ρ]; abel
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · have ht : 12 * Real.sqrt d * κ ≤ d⁻¹ :=
        numeric_state d (Fintype.card ι : ℝ) ℓ ε hd hD hℓD hε hε1
      have hsplit : ρ z = (((d⁻¹ - 12 * Real.sqrt d * κ : ℝ)) : ℂ) • (1 : Mat I) +
          (((12 * Real.sqrt d * κ : ℝ) : ℂ) • (1 : Mat I) + cX e (xz z)) := by
        simp only [ρ]
        rw [hσ]
        push_cast
        rw [sub_smul]
        abel
      rw [hsplit]
      exact (Matrix.PosSemidef.one.smul (Complex.zero_le_real.mpr (sub_nonneg.mpr ht))).add hpsd
    · simp only [ρ]
      rw [Matrix.trace_add, cX_trace e htr, add_zero]
      exact hσS.2
    · rw [hdiff]
      rw [hhsX] at hhs
      exact numeric_far d ℓ ε _ hd0 hℓpos hε hhs
  have hρS : ∀ z, IsState (ρ z) := by
    intro z
    by_cases hz : good z
    · exact (hgoodfacts z hz).1
    · rw [hρbad z hz]; exact hσS
  have hpair : ∀ z z' : Lt → Bool, ∏ j, (Matrix.trace (b j * P.encoder j (ρ z) * b j *
      (b j * P.encoder j (ρ z') * b j))).re ≤
      Real.exp (∑ k : Lt, κ ^ 2 * μ k.1 * sgn (z k) * sgn (z' k)) +
        ((if good z then 0 else 1) + (if good z' then 0 else 1)) := by
    intro z z'
    have hF : ∀ j, (Matrix.trace (b j * P.encoder j (ρ z) * b j *
        (b j * P.encoder j (ρ z') * b j))).re =
        1 + (Matrix.trace (Λ j (cX e (xz z)) * Λ j (cX e (xz z')))).re := by
      intro j
      rw [hΛ, hΛ]
      exact F_eq _ (P.channel j) (b j) σ (hbS j) hσS.2 _ _ (cX_trace e htr _) (cX_trace e htr _)
    have hprod : ∏ j, (Matrix.trace (b j * P.encoder j (ρ z) * b j *
        (b j * P.encoder j (ρ z') * b j))).re ≤ Real.exp (xz z ⬝ᵥ (G *ᵥ xz z')) := by
      rw [hGdef, ← gram_quad, Real.exp_sum]
      apply Finset.prod_le_prod
      · intro j _
        exact F_nonneg _ (P.channel j) (b j) (hb j).1 _ _ (hρS z).1 (hρS z').1
      · intro j _
        rw [hF j]
        linarith [Real.add_one_le_exp
          ((Matrix.trace (Λ j (cX e (xz z)) * Λ j (cX e (xz z')))).re)]
    refine le_trans hprod ?_
    have hpos := Real.exp_pos (∑ k : Lt, κ ^ 2 * μ k.1 * sgn (z k) * sgn (z' k))
    by_cases hz : good z
    · by_cases hz' : good z'
      · have : xz z ⬝ᵥ (G *ᵥ xz z') = ∑ k : Lt, κ ^ 2 * μ k.1 * sgn (z k) * sgn (z' k) := by
          simp only [xz, if_pos hz, if_pos hz', w]
          rw [Finset.smul_sum, Finset.smul_sum]
          simp_rw [smul_smul]
          rw [eig_quad G (fun k : Lt => u k.1) (fun k => μ k.1) hu' (fun k => hGu k.1)]
          apply Finset.sum_congr rfl; intro k _; ring
        rw [this, if_pos hz, if_pos hz']
        linarith
      · have : xz z' = 0 := by simp only [xz, if_neg hz']
        rw [this, Matrix.mulVec_zero, dotProduct_zero, Real.exp_zero, if_neg hz']
        split_ifs <;> linarith
    · have : xz z = 0 := by simp only [xz, if_neg hz]
      rw [this, zero_dotProduct, Real.exp_zero, if_neg hz]
      split_ifs <;> linarith
  set y : ℝ := ℓ * (κ ^ 2 * θ) ^ 2 / 2 with hy
  have hy0 : 0 ≤ y := by positivity
  have hy1 : y ≤ 1 / 1000 :=
    numeric_y d (Fintype.card ι : ℝ) ℓ T m (Fintype.card J : ℝ) ε hd hD hℓD hT0 hTle
      (by exact_mod_cast Fintype.card_pos) hε hm
  set N : ℝ := (Fintype.card (Lt → Bool) : ℝ) with hN
  have hN2 : N = (2 : ℝ) ^ Fintype.card Lt := by
    rw [hN, Fintype.card_fun, Fintype.card_bool]; push_cast; ring
  have hNpos : 0 < N := by rw [hN2]; positivity
  set bc : ℝ := ((Finset.univ.filter fun z : Lt → Bool => ¬ good z).card : ℝ) with hbc
  set gc : ℝ := ((Finset.univ.filter fun z : Lt → Bool => good z).card : ℝ) with hgc
  have hbcN : bc ≤ N / 1000 := by rw [hN2]; exact hbad
  have hgb : gc + bc = N := by
    rw [hgc, hbc, hN]
    have := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Lt → Bool)))
      (fun z => good z)
    rw [Finset.card_univ] at this
    exact_mod_cast this
  have hsum : ∑ z : Lt → Bool, ∑ z' : Lt → Bool, ∏ j, (Matrix.trace (b j * P.encoder j (ρ z) * b j *
      (b j * P.encoder j (ρ z') * b j))).re ≤ N ^ 2 * Real.exp y + 2 * N * bc := by
    have hmgf := mgf_bound (fun k : Lt => κ ^ 2 * μ k.1)
    have hc2 : (∑ k : Lt, (κ ^ 2 * μ k.1) ^ 2) / 2 ≤ y := by
      have : ∑ k : Lt, (κ ^ 2 * μ k.1) ^ 2 ≤ ∑ k : Lt, (κ ^ 2 * θ) ^ 2 := by
        apply Finset.sum_le_sum; intro k _
        apply pow_le_pow_left₀ (by have := hμ0 k.1; positivity)
        exact mul_le_mul_of_nonneg_left k.2 (by positivity)
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at this
      rw [← hℓ] at this
      rw [hy]
      linarith
    have hmgf' : ∑ z : Lt → Bool, ∑ z' : Lt → Bool,
        Real.exp (∑ k : Lt, κ ^ 2 * μ k.1 * sgn (z k) * sgn (z' k)) ≤ N ^ 2 * Real.exp y := by
      refine le_trans hmgf ?_
      rw [← hN2]
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hc2) (by positivity)
    have hind : ∑ z : Lt → Bool, ∑ z' : Lt → Bool,
        ((if good z then (0 : ℝ) else 1) + (if good z' then 0 else 1)) = 2 * N * bc := by
      simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      rw [← Finset.mul_sum, ind_sum, ← hN, ← hbc]
      ring
    calc _ ≤ ∑ z : Lt → Bool, ∑ z' : Lt → Bool,
          (Real.exp (∑ k : Lt, κ ^ 2 * μ k.1 * sgn (z k) * sgn (z' k)) +
            ((if good z then (0 : ℝ) else 1) + (if good z' then 0 else 1))) :=
          Finset.sum_le_sum (fun z _ => Finset.sum_le_sum (fun z' _ => hpair z z'))
      _ = ∑ z : Lt → Bool, ∑ z' : Lt → Bool,
            Real.exp (∑ k : Lt, κ ^ 2 * μ k.1 * sgn (z k) * sgn (z' k)) +
          ∑ z : Lt → Bool, ∑ z' : Lt → Bool,
            ((if good z then (0 : ℝ) else 1) + (if good z' then 0 else 1)) := by
          rw [← Finset.sum_add_distrib]
          apply Finset.sum_congr rfl; intro z _
          rw [← Finset.sum_add_distrib]
      _ ≤ N ^ 2 * Real.exp y + 2 * N * bc := by rw [hind]; linarith
  haveI : Nonempty (Lt → Bool) := ⟨fun _ => true⟩
  have hLC := Tools.lecam_chi_square P.encoder P.channel σ hσS b hb hbS P.effect
    P.effect_valid ρ hρS
  change (acceptance P σ - (∑ z, acceptance P (ρ z)) / N) ^ 2 ≤
    (∑ z, ∑ z', ∏ j, (Matrix.trace (b j * P.encoder j (ρ z) * b j *
      (b j * P.encoder j (ρ z') * b j))).re) / N ^ 2 - 1 at hLC
  by_contra hcon
  push_neg at hcon
  have hacc : ∀ z, acceptance P (ρ z) ≤
      acceptance P σ - 3 / 10 * (if good z then (1 : ℝ) else 0) := by
    intro z
    by_cases hz : good z
    · rw [if_pos hz]
      have := hcon (ρ z) (hgoodfacts z hz).1 (hgoodfacts z hz).2
      linarith
    · rw [if_neg hz, hρbad z hz]; linarith
  have hsumacc : ∑ z, acceptance P (ρ z) ≤ N * acceptance P σ - 3 / 10 * gc := by
    calc ∑ z, acceptance P (ρ z) ≤ ∑ z, (acceptance P σ - 3 / 10 * (if good z then (1 : ℝ) else 0)) :=
          Finset.sum_le_sum (fun z _ => hacc z)
      _ = N * acceptance P σ - 3 / 10 * gc := by
          rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ind_sum', ← hgc]
          simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← hN]
  have hA : 2997 / 10000 ≤ acceptance P σ - (∑ z, acceptance P (ρ z)) / N := by
    have : (∑ z, acceptance P (ρ z)) / N ≤ acceptance P σ - 2997 / 10000 := by
      rw [div_le_iff₀ hNpos]
      nlinarith
    linarith
  have hR : (∑ z, ∑ z', ∏ j, (Matrix.trace (b j * P.encoder j (ρ z) * b j *
      (b j * P.encoder j (ρ z') * b j))).re) / N ^ 2 - 1 ≤ Real.exp y + 2 / 1000 - 1 := by
    have : (∑ z, ∑ z', ∏ j, (Matrix.trace (b j * P.encoder j (ρ z) * b j *
        (b j * P.encoder j (ρ z') * b j))).re) / N ^ 2 ≤ Real.exp y + 2 / 1000 := by
      rw [div_le_iff₀ (by positivity)]
      nlinarith
    linarith
  exact numeric_final y _ 0 hy0 hy1 hA (le_trans hLC hR)
end core
end LBF
namespace LBF
end LBF
theorem solution (n q : ℕ) (hq : 1 ≤ q) (hqn : q ≤ n)
    (ε : ℝ) (hε : 0 < ε) (hε1 : ε ≤ 1 / 400) (m : ℕ)
    (P : Protocol (Bits n) (Bits q) m)
    (hP : ∀ j, (P.encoder j (maximallyMixed n)).PosDef)
    (hm : (m : ℝ) < (1 / 100000 : ℝ) * (2 : ℝ) ^ (3 * n) / ((2 : ℝ) ^ (2 * q) * ε ^ 2)) :
    ∃ ρ : Mat (Bits n), IsState ρ ∧ ε ≤ WildeQIT.traceNorm (ρ - maximallyMixed n) ∧
      acceptance P (maximallyMixed n) - 3 / 10 < acceptance P ρ := by
  have hn : 1 ≤ n := le_trans hq hqn
  have hcI := LBF.card_bits n
  have hcJ := LBF.card_bits q
  refine LBF.core (LBF.pe n) (LBF.pe_herm n hn) (LBF.pe_ortho n hn) (LBF.pe_trace n hn)
    ?_ ?_ (maximallyMixed n) ?_ ε hε hε1 m P hP ?_
  · rw [hcI]
    calc (2 : ℝ) = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ n := pow_le_pow_right₀ (by norm_num) hn
  · rw [LBF.card_iota, hcI]
  · unfold maximallyMixed
    rw [hcI]
    push_cast
    rfl
  · rw [hcI, hcJ]
    convert hm using 2
    · rw [pow_mul']
    · rw [pow_mul']
