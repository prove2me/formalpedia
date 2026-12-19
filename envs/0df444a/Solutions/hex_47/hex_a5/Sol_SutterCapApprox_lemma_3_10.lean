-- Prove2me | solution 1 for SutterCapApprox.lemma_3_10
-- status  : ACCEPTED   (prove)
-- author  : @Brian Carpenter
-- created : 2026-12-19T05:00:02.37704+00:00
-- url     : https://prove2.me/submissions/23097b8a-b6c8-4d83-81d9-25fb882b0a41

import Mathlib
import Definitions.hex_73.hex_02.Def_SutterCapApprox_Continuous

namespace F3

open Matrix
open ShadowTomography.QuantumLB (vnEntropy)
open scoped ComplexOrder

variable {m : ℕ}

lemma star_mul_self_ofReal (z : ℂ) : star z * z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
  push_cast
  exact Complex.conj_mul' z

lemma mul_star_self_ofReal (z : ℂ) : z * star z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
  push_cast
  exact Complex.mul_conj' z

/-- Trace of a diagonal conjugated by an isometry. -/
lemma trace_diag_conj (U : Matrix (Fin m) (Fin m) ℂ) (hU : Uᴴ * U = 1) (d : Fin m → ℂ) :
    (U * Matrix.diagonal d * Uᴴ).trace = ∑ i, d i := by
  rw [Matrix.trace_mul_cycle, hU, Matrix.one_mul, Matrix.trace_diagonal]

/-- Row sums of squared moduli of a unitary. -/
lemma row_sum_normSq (W : Matrix (Fin m) (Fin m) ℂ) (hW : W * Wᴴ = 1) (i : Fin m) :
    ∑ j, ‖W i j‖ ^ 2 = 1 := by
  have h := congrFun (congrFun hW i) i
  rw [Matrix.mul_apply] at h
  simp only [Matrix.conjTranspose_apply, Matrix.one_apply_eq] at h
  have h2 : ∑ j, W i j * star (W i j) = ∑ j, ((‖W i j‖ ^ 2 : ℝ) : ℂ) :=
    Finset.sum_congr rfl fun j _ => mul_star_self_ofReal _
  rw [h2, ← Complex.ofReal_sum] at h
  exact_mod_cast h

/-- Column sums of squared moduli of a unitary. -/
lemma col_sum_normSq (W : Matrix (Fin m) (Fin m) ℂ) (hW : Wᴴ * W = 1) (j : Fin m) :
    ∑ i, ‖W i j‖ ^ 2 = 1 := by
  have h := congrFun (congrFun hW j) j
  rw [Matrix.mul_apply] at h
  simp only [Matrix.conjTranspose_apply, Matrix.one_apply_eq] at h
  have h2 : ∑ i, star (W i j) * W i j = ∑ i, ((‖W i j‖ ^ 2 : ℝ) : ℂ) :=
    Finset.sum_congr rfl fun i _ => star_mul_self_ofReal _
  rw [h2, ← Complex.ofReal_sum] at h
  exact_mod_cast h

/-- Entrywise squared modulus sum equals `tr Aᴴ A`. -/
lemma sum_normSq_eq_trace (A : Matrix (Fin m) (Fin m) ℂ) :
    ∑ i, ∑ j, ‖A i j‖ ^ 2 = (Aᴴ * A).trace.re := by
  have h : (Aᴴ * A).trace = ((∑ i, ∑ j, ‖A j i‖ ^ 2 : ℝ) : ℂ) := by
    rw [Matrix.trace, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Matrix.diag_apply, Matrix.mul_apply, Complex.ofReal_sum]
    exact Finset.sum_congr rfl fun j _ => by
      rw [Matrix.conjTranspose_apply]; exact star_mul_self_ofReal _
  rw [h, Complex.ofReal_re]
  exact Finset.sum_comm

/-- `traceNorm A = ∑ √λᵢ(AᴴA)`. -/
lemma traceNorm_eq_sum_sqrt_eigs (A : Matrix (Fin m) (Fin m) ℂ) :
    SuperaddPerm.traceNorm A
      = ∑ i, Real.sqrt ((Matrix.isHermitian_conjTranspose_mul_self A).eigenvalues i) := by
  classical
  have hH : (Aᴴ * A).IsHermitian := Matrix.isHermitian_conjTranspose_mul_self A
  unfold SuperaddPerm.traceNorm SuperaddPerm.msqrt SuperaddPerm.hermFun
  rw [dif_pos hH]
  rw [Matrix.IsHermitian.cfc, Unitary.conjStarAlgAut_apply, Matrix.trace_mul_cycle,
    Unitary.coe_star_mul_self, Matrix.one_mul]
  simp [Matrix.trace_diagonal]

/-- `∑ λᵢ(AᴴA) = ‖A‖_F²`. -/
lemma sum_eigs_eq_frobsq (A : Matrix (Fin m) (Fin m) ℂ) :
    ∑ i, (Matrix.isHermitian_conjTranspose_mul_self A).eigenvalues i
      = ∑ i, ∑ j, ‖A i j‖ ^ 2 := by
  have hH : (Aᴴ * A).IsHermitian := Matrix.isHermitian_conjTranspose_mul_self A
  have h1 : (Aᴴ * A).trace = ∑ i, ((hH.eigenvalues i : ℝ) : ℂ) := hH.trace_eq_sum_eigenvalues
  have h2 := congrArg Complex.re h1
  rw [sum_normSq_eq_trace A]
  simpa using h2.symm

/-- Frobenius norm is dominated by the trace norm. -/
lemma frob_le_traceNorm (A : Matrix (Fin m) (Fin m) ℂ) :
    Real.sqrt (∑ i, ∑ j, ‖A i j‖ ^ 2) ≤ SuperaddPerm.traceNorm A := by
  classical
  have hH : (Aᴴ * A).IsHermitian := Matrix.isHermitian_conjTranspose_mul_self A
  have hPSD : (Aᴴ * A).PosSemidef := Matrix.posSemidef_conjTranspose_mul_self A
  have hnn : ∀ i, 0 ≤ hH.eigenvalues i := fun i => hPSD.eigenvalues_nonneg i
  rw [traceNorm_eq_sum_sqrt_eigs, ← sum_eigs_eq_frobsq]
  have hS0 : 0 ≤ ∑ i, Real.sqrt (hH.eigenvalues i) :=
    Finset.sum_nonneg fun i _ => Real.sqrt_nonneg _
  have hsq : ∑ i, hH.eigenvalues i ≤ (∑ i, Real.sqrt (hH.eigenvalues i)) ^ 2 := by
    have h := Finset.sum_sq_le_sq_sum_of_nonneg (s := (Finset.univ : Finset (Fin m)))
      (f := fun i => Real.sqrt (hH.eigenvalues i)) (fun i _ => Real.sqrt_nonneg _)
    refine le_trans (le_of_eq ?_) h
    exact (Finset.sum_congr rfl fun i _ => (Real.sq_sqrt (hnn i)).symm)
  calc Real.sqrt (∑ i, hH.eigenvalues i)
      ≤ Real.sqrt ((∑ i, Real.sqrt (hH.eigenvalues i)) ^ 2) := Real.sqrt_le_sqrt hsq
    _ = _ := Real.sqrt_sq hS0

/-- Hilbert–Schmidt Cauchy–Schwarz for the trace pairing. -/
lemma norm_trace_mul_le (C B : Matrix (Fin m) (Fin m) ℂ) :
    ‖(C * B).trace‖
      ≤ Real.sqrt (∑ i, ∑ j, ‖C i j‖ ^ 2) * Real.sqrt (∑ i, ∑ j, ‖B i j‖ ^ 2) := by
  classical
  set g : Fin m × Fin m → ℝ := fun p => ‖C p.1 p.2‖ with hg
  set h : Fin m × Fin m → ℝ := fun p => ‖B p.2 p.1‖ with hh
  have hgs : ∑ p, (g p) ^ 2 = ∑ i, ∑ j, ‖C i j‖ ^ 2 := by
    rw [Fintype.sum_prod_type]
  have hhs : ∑ p, (h p) ^ 2 = ∑ i, ∑ j, ‖B i j‖ ^ 2 := by
    rw [Fintype.sum_prod_type]
    exact Finset.sum_comm
  have hge : ∀ p, 0 ≤ g p := fun p => norm_nonneg _
  have hhe : ∀ p, 0 ≤ h p := fun p => norm_nonneg _
  have hA0 : 0 ≤ ∑ p, (g p) ^ 2 := Finset.sum_nonneg fun p _ => sq_nonneg _
  have hB0 : 0 ≤ ∑ p, (h p) ^ 2 := Finset.sum_nonneg fun p _ => sq_nonneg _
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin m × Fin m)) g h
  have hsum0 : 0 ≤ ∑ p, g p * h p :=
    Finset.sum_nonneg fun p _ => mul_nonneg (hge p) (hhe p)
  have hstep : ∑ p, g p * h p
      ≤ Real.sqrt (∑ p, (g p) ^ 2) * Real.sqrt (∑ p, (h p) ^ 2) := by
    have hprod : Real.sqrt (∑ p, (g p) ^ 2) * Real.sqrt (∑ p, (h p) ^ 2)
        = Real.sqrt ((∑ p, (g p) ^ 2) * (∑ p, (h p) ^ 2)) := (Real.sqrt_mul hA0 _).symm
    rw [hprod]
    calc ∑ p, g p * h p = Real.sqrt ((∑ p, g p * h p) ^ 2) := (Real.sqrt_sq hsum0).symm
      _ ≤ _ := Real.sqrt_le_sqrt hcs
  have htr : ‖(C * B).trace‖ ≤ ∑ p, g p * h p := by
    have e : (C * B).trace = ∑ p : Fin m × Fin m, C p.1 p.2 * B p.2 p.1 := by
      rw [Fintype.sum_prod_type, Matrix.trace]
      exact Finset.sum_congr rfl fun i _ => by rw [Matrix.diag_apply, Matrix.mul_apply]
    rw [e]
    refine le_trans (norm_sum_le _ _) ?_
    exact Finset.sum_le_sum fun p _ => le_of_eq (norm_mul _ _)
  calc ‖(C * B).trace‖ ≤ ∑ p, g p * h p := htr
    _ ≤ Real.sqrt (∑ p, (g p) ^ 2) * Real.sqrt (∑ p, (h p) ^ 2) := hstep
    _ = _ := by rw [hgs, hhs]

/-- Conjugated diagonals multiply diagonally. -/
lemma conj_diag_mul (U : Matrix (Fin m) (Fin m) ℂ) (hU : Uᴴ * U = 1) (d e : Fin m → ℂ) :
    (U * Matrix.diagonal d * Uᴴ) * (U * Matrix.diagonal e * Uᴴ)
      = U * Matrix.diagonal (fun i => d i * e i) * Uᴴ := by
  calc (U * Matrix.diagonal d * Uᴴ) * (U * Matrix.diagonal e * Uᴴ)
      = U * Matrix.diagonal d * (Uᴴ * U) * Matrix.diagonal e * Uᴴ := by
        simp only [Matrix.mul_assoc]
    _ = U * (Matrix.diagonal d * Matrix.diagonal e) * Uᴴ := by
        rw [hU]; simp only [Matrix.mul_one, Matrix.mul_assoc]
    _ = _ := by rw [Matrix.diagonal_mul_diagonal]

/-- Trace of `W Dμ Wᴴ Dε`. -/
lemma trace_W_diag (W : Matrix (Fin m) (Fin m) ℂ) (mu e : Fin m → ℂ) :
    (W * Matrix.diagonal mu * Wᴴ * Matrix.diagonal e).trace
      = ∑ i, (∑ j, mu j * (W i j * star (W i j))) * e i := by
  classical
  rw [Matrix.trace]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Matrix.diag_apply, Matrix.mul_diagonal]
  congr 1
  rw [Matrix.mul_apply]
  exact Finset.sum_congr rfl fun j _ => by
    rw [Matrix.mul_diagonal, Matrix.conjTranspose_apply]; ring

/-- Pointwise Gibbs step: for `0 ≤ b` and `0 < a`, `b * (log b - log a) ≥ b - a`. -/
lemma gibbs_pt {a b : ℝ} (ha : 0 < a) (hb : 0 ≤ b) :
    b - a ≤ b * (Real.log b - Real.log a) := by
  rcases eq_or_lt_of_le hb with h | hbpos
  · simp [← h, le_of_lt ha]
  · have ht : 0 < a / b := div_pos ha hbpos
    have h1 : Real.log (a / b) ≤ a / b - 1 := Real.log_le_sub_one_of_pos ht
    have h2 : Real.log (a / b) = Real.log a - Real.log b := Real.log_div (ne_of_gt ha) (ne_of_gt hbpos)
    rw [h2] at h1
    have h3 : b * (Real.log a - Real.log b) ≤ b * (a / b - 1) :=
      mul_le_mul_of_nonneg_left h1 hb
    have h4 : b * (a / b - 1) = a - b := by field_simp
    rw [h4] at h3
    nlinarith [h3]

/-- Klein's inequality, in the doubly-stochastic form. -/
lemma klein_sum {m : ℕ} (lam mu : Fin m → ℝ) (P : Fin m → Fin m → ℝ)
    (hlam : ∀ i, 0 < lam i) (hmu : ∀ j, 0 ≤ mu j)
    (hP : ∀ i j, 0 ≤ P i j)
    (hPcol : ∀ j, ∑ i, P i j = 1) (hProw : ∀ i, ∑ j, P i j = 1)
    (hlam1 : ∑ i, lam i = 1) (hmu1 : ∑ j, mu j = 1) :
    ∑ i, (∑ j, P i j * mu j) * Real.log (lam i) ≤ ∑ j, mu j * Real.log (mu j) := by
  classical
  have key : (0:ℝ) ≤ ∑ i, ∑ j, P i j * (mu j * (Real.log (mu j) - Real.log (lam i))) := by
    have h0 : ∑ i, ∑ j, P i j * (mu j - lam i) = 0 := by
      have e1 : ∀ i, ∑ j, P i j * (mu j - lam i)
          = (∑ j, P i j * mu j) - lam i := by
        intro i
        rw [Finset.sum_congr rfl (fun j _ => by ring :
          ∀ j ∈ Finset.univ, P i j * (mu j - lam i) = P i j * mu j - P i j * lam i)]
        rw [Finset.sum_sub_distrib, ← Finset.sum_mul, hProw i, one_mul]
      rw [Finset.sum_congr rfl (fun i _ => e1 i), Finset.sum_sub_distrib, hlam1]
      rw [Finset.sum_comm]
      rw [Finset.sum_congr rfl (fun j _ => by rw [← Finset.sum_mul, hPcol j, one_mul] :
        ∀ j ∈ Finset.univ, ∑ i, P i j * mu j = mu j)]
      rw [hmu1]; ring
    have hmono : ∑ i, ∑ j, P i j * (mu j - lam i)
        ≤ ∑ i, ∑ j, P i j * (mu j * (Real.log (mu j) - Real.log (lam i))) := by
      refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
      exact mul_le_mul_of_nonneg_left (gibbs_pt (hlam i) (hmu j)) (hP i j)
    linarith [h0 ▸ hmono]
  have expand : ∑ i, ∑ j, P i j * (mu j * (Real.log (mu j) - Real.log (lam i)))
      = (∑ j, mu j * Real.log (mu j)) - ∑ i, (∑ j, P i j * mu j) * Real.log (lam i) := by
    have e1 : ∀ i, ∑ j, P i j * (mu j * (Real.log (mu j) - Real.log (lam i)))
        = (∑ j, P i j * (mu j * Real.log (mu j))) - (∑ j, P i j * mu j) * Real.log (lam i) := by
      intro i
      rw [Finset.sum_congr rfl (fun j _ => by ring :
        ∀ j ∈ Finset.univ, P i j * (mu j * (Real.log (mu j) - Real.log (lam i)))
          = P i j * (mu j * Real.log (mu j)) - P i j * mu j * Real.log (lam i))]
      rw [Finset.sum_sub_distrib, ← Finset.sum_mul]
    rw [Finset.sum_congr rfl (fun i _ => e1 i), Finset.sum_sub_distrib]
    congr 1
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ => by
      rw [← Finset.sum_mul, hPcol j, one_mul]
  rw [expand] at key
  linarith

/-- Klein's inequality in base-2 logarithms. -/
lemma klein_sum_logb {m : ℕ} (lam mu : Fin m → ℝ) (P : Fin m → Fin m → ℝ)
    (hlam : ∀ i, 0 < lam i) (hmu : ∀ j, 0 ≤ mu j)
    (hP : ∀ i j, 0 ≤ P i j)
    (hPcol : ∀ j, ∑ i, P i j = 1) (hProw : ∀ i, ∑ j, P i j = 1)
    (hlam1 : ∑ i, lam i = 1) (hmu1 : ∑ j, mu j = 1) :
    ∑ i, (∑ j, P i j * mu j) * Real.logb 2 (lam i) ≤ ∑ j, mu j * Real.logb 2 (mu j) := by
  have hl2 : (0:ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have h := klein_sum lam mu P hlam hmu hP hPcol hProw hlam1 hmu1
  have e1 : ∑ i, (∑ j, P i j * mu j) * Real.logb 2 (lam i)
      = (∑ i, (∑ j, P i j * mu j) * Real.log (lam i)) / Real.log 2 := by
    rw [Finset.sum_div]
    exact Finset.sum_congr rfl fun i _ => by rw [Real.logb]; ring
  have e2 : ∑ j, mu j * Real.logb 2 (mu j)
      = (∑ j, mu j * Real.log (mu j)) / Real.log 2 := by
    rw [Finset.sum_div]
    exact Finset.sum_congr rfl fun j _ => by rw [Real.logb]; ring
  rw [e1, e2]
  gcongr

/-- The numeric step `−log₂c/2 ≤ log₂((ce)⁻¹ ∨ e)`. -/
lemma k_le_bound (c : ℝ) (hc : 0 < c) (hc1 : c ≤ 1) :
    -Real.logb 2 c / 2 ≤ Real.logb 2 (max (1 / (c * Real.exp 1)) (Real.exp 1)) := by
  have he : (1:ℝ) < Real.exp 1 := by
    have := Real.exp_one_gt_d9; linarith
  have hL0 : 0 < Real.logb 2 (Real.exp 1) := Real.logb_pos (by norm_num) he
  have hu0 : 0 ≤ -Real.logb 2 c := by
    have : Real.logb 2 c ≤ 0 := Real.logb_nonpos (by norm_num) hc.le hc1
    linarith
  rcases le_or_gt (-Real.logb 2 c) (2 * Real.logb 2 (Real.exp 1)) with h | h
  · have hmono : Real.logb 2 (Real.exp 1)
        ≤ Real.logb 2 (max (1 / (c * Real.exp 1)) (Real.exp 1)) := by
      gcongr
      · norm_num
      · exact le_max_right _ _
    linarith
  · have heq : Real.logb 2 (1 / (c * Real.exp 1))
        = -Real.logb 2 c - Real.logb 2 (Real.exp 1) := by
      rw [one_div, Real.logb_inv,
        Real.logb_mul (ne_of_gt hc) (ne_of_gt (Real.exp_pos 1))]
      ring
    have hmono : Real.logb 2 (1 / (c * Real.exp 1))
        ≤ Real.logb 2 (max (1 / (c * Real.exp 1)) (Real.exp 1)) := by
      gcongr
      · norm_num
      · exact le_max_left _ _
    rw [heq] at hmono
    linarith

lemma traceNorm_neg (A : Matrix (Fin m) (Fin m) ℂ) :
    SuperaddPerm.traceNorm (-A) = SuperaddPerm.traceNorm A := by
  unfold SuperaddPerm.traceNorm
  simp

lemma traceNorm_nonneg (A : Matrix (Fin m) (Fin m) ℂ) :
    0 ≤ SuperaddPerm.traceNorm A := by
  rw [traceNorm_eq_sum_sqrt_eigs]
  exact Finset.sum_nonneg fun i _ => Real.sqrt_nonneg _

/-- Spectral decomposition with an explicit unitary factor. -/
lemma spectral_data (A : Matrix (Fin m) (Fin m) ℂ) (hA : A.IsHermitian) :
    ∃ U : Matrix (Fin m) (Fin m) ℂ, Uᴴ * U = 1 ∧ U * Uᴴ = 1 ∧
      A = U * Matrix.diagonal (fun i => ((hA.eigenvalues i : ℝ) : ℂ)) * Uᴴ := by
  refine ⟨(hA.eigenvectorUnitary : Matrix (Fin m) (Fin m) ℂ), ?_, ?_, ?_⟩
  · rw [← Matrix.star_eq_conjTranspose]; exact Unitary.coe_star_mul_self _
  · rw [← Matrix.star_eq_conjTranspose, ← Unitary.coe_star]; exact Unitary.coe_mul_star_self _
  · conv_lhs => rw [hA.spectral_theorem]
    rw [Unitary.conjStarAlgAut_apply]
    rfl

lemma conj_diag_conjTranspose (U : Matrix (Fin m) (Fin m) ℂ) (d : Fin m → ℝ) :
    (U * Matrix.diagonal (fun i => ((d i : ℝ) : ℂ)) * Uᴴ)ᴴ
      = U * Matrix.diagonal (fun i => ((d i : ℝ) : ℂ)) * Uᴴ := by
  simp [Matrix.conjTranspose_mul, Matrix.diagonal_conjTranspose, Matrix.mul_assoc,
    Pi.star_def]

lemma eig_sum_one {A : Matrix (Fin m) (Fin m) ℂ} (hA : A.IsHermitian) (htr : A.trace = 1) :
    ∑ i, hA.eigenvalues i = 1 := by
  have h1 : A.trace = ∑ i, ((hA.eigenvalues i : ℝ) : ℂ) := hA.trace_eq_sum_eigenvalues
  rw [htr, ← Complex.ofReal_sum] at h1
  exact_mod_cast h1.symm

/-- One-sided entropy difference bound.  `sig` is the state whose spectrum is bounded below
by `c`; the comparison operator `B = log₂ sig + k·1` is built from it. -/
lemma entropy_diff_le (hm : 1 ≤ m) (rho sig : Matrix (Fin m) (Fin m) ℂ)
    (hR : rho.IsHermitian) (hS : sig.IsHermitian)
    (hrP : rho.PosSemidef) (hsP : sig.PosSemidef)
    (hrT : rho.trace = 1) (hsT : sig.trace = 1)
    (c : ℝ) (hc : 0 < c) (hcs : ∀ i, c ≤ hS.eigenvalues i) :
    vnEntropy rho - vnEntropy sig
      ≤ Real.sqrt m * (-Real.logb 2 c / 2) * SuperaddPerm.traceNorm (sig - rho) := by
  classical
  have : NeZero m := ⟨by omega⟩
  -- entropies as sums over the canonical spectra
  have hHr : vnEntropy rho = -∑ j, hR.eigenvalues j * Real.logb 2 (hR.eigenvalues j) := by
    unfold vnEntropy; rw [dif_pos hR]
  have hHs : vnEntropy sig = -∑ i, hS.eigenvalues i * Real.logb 2 (hS.eigenvalues i) := by
    unfold vnEntropy; rw [dif_pos hS]
  obtain ⟨U, hUU, hUU', hspecS⟩ := spectral_data sig hS
  obtain ⟨V, hVV, hVV', hspecR⟩ := spectral_data rho hR
  set lam : Fin m → ℝ := hS.eigenvalues with hlamdef
  set mu : Fin m → ℝ := hR.eigenvalues with hmudef
  set k : ℝ := -Real.logb 2 c / 2 with hkdef
  obtain ⟨fl, hfl⟩ : ∃ fl : Fin m → ℝ, ∀ i, fl i = Real.logb 2 (lam i) + k :=
    ⟨fun i => Real.logb 2 (lam i) + k, fun _ => rfl⟩
  obtain ⟨B, hBdef⟩ : ∃ B : Matrix (Fin m) (Fin m) ℂ,
      B = U * Matrix.diagonal (fun i => ((fl i : ℝ) : ℂ)) * Uᴴ := ⟨_, rfl⟩
  obtain ⟨W, hWdef⟩ : ∃ W : Matrix (Fin m) (Fin m) ℂ, W = Uᴴ * V := ⟨_, rfl⟩
  have hWh : Wᴴ = Vᴴ * U := by
    rw [hWdef, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
  have hWW : Wᴴ * W = 1 := by
    rw [hWh, hWdef]
    calc Vᴴ * U * (Uᴴ * V) = Vᴴ * (U * Uᴴ) * V := by simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hUU', Matrix.mul_one, hVV]
  have hWW' : W * Wᴴ = 1 := by
    rw [hWh, hWdef]
    calc Uᴴ * V * (Vᴴ * U) = Uᴴ * (V * Vᴴ) * U := by simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hVV', Matrix.mul_one, hUU]
  -- spectral facts
  have hlam_nn : ∀ i, 0 ≤ lam i := fun i => hsP.eigenvalues_nonneg i
  have hmu_nn : ∀ j, 0 ≤ mu j := fun j => hrP.eigenvalues_nonneg j
  have hlam1 : ∑ i, lam i = 1 := eig_sum_one hS hsT
  have hmu1 : ∑ j, mu j = 1 := eig_sum_one hR hrT
  have hlam_pos : ∀ i, 0 < lam i := fun i => lt_of_lt_of_le hc (hcs i)
  have hlam_le1 : ∀ i, lam i ≤ 1 := by
    intro i
    calc lam i ≤ ∑ j, lam j := Finset.single_le_sum (fun j _ => hlam_nn j) (Finset.mem_univ i)
      _ = 1 := hlam1
  have hc1 : c ≤ 1 := le_trans (hcs ⟨0, by omega⟩) (hlam_le1 _)
  have hk0 : 0 ≤ k := by
    have h : Real.logb 2 c ≤ 0 := Real.logb_nonpos (by norm_num) hc.le hc1
    rw [hkdef]; linarith
  have hfl_abs : ∀ i, |fl i| ≤ k := by
    intro i
    have h1 : Real.logb 2 c ≤ Real.logb 2 (lam i) := by
      gcongr
      · norm_num
      · exact hcs i
    have h2 : Real.logb 2 (lam i) ≤ 0 :=
      Real.logb_nonpos (by norm_num) (hlam_nn i) (hlam_le1 i)
    have h3 : Real.logb 2 c = -(2 * k) := by rw [hkdef]; ring
    rw [h3] at h1
    rw [abs_le, hfl i]
    constructor <;> linarith
  -- the comparison weights
  obtain ⟨a, ha⟩ : ∃ a : Fin m → ℝ, ∀ i, a i = ∑ j, ‖W i j‖ ^ 2 * mu j :=
    ⟨fun i => ∑ j, ‖W i j‖ ^ 2 * mu j, fun _ => rfl⟩
  have ha1 : ∑ i, a i = 1 := by
    rw [Finset.sum_congr rfl (fun i _ => ha i), Finset.sum_comm]
    rw [Finset.sum_congr rfl (fun j (_ : j ∈ Finset.univ) => by
      rw [← Finset.sum_mul, col_sum_normSq W hWW j, one_mul])]
    exact hmu1
  -- trace identities
  have htrS : (sig * B).trace.re = ∑ i, lam i * fl i := by
    rw [hBdef]
    conv_lhs => rw [hspecS]
    rw [conj_diag_mul U hUU, trace_diag_conj U hUU]
    have e : ∀ i : Fin m, ((lam i : ℝ) : ℂ) * ((fl i : ℝ) : ℂ) = ((lam i * fl i : ℝ) : ℂ) := by
      intro i; push_cast; ring
    rw [Finset.sum_congr rfl (fun i (_ : i ∈ Finset.univ) => e i), ← Complex.ofReal_sum,
      Complex.ofReal_re]
  have htrR : (rho * B).trace.re = ∑ i, a i * fl i := by
    have e1 : rho * B
        = (V * Matrix.diagonal (fun j => ((mu j : ℝ) : ℂ)) * Vᴴ * U
            * Matrix.diagonal (fun i => ((fl i : ℝ) : ℂ))) * Uᴴ := by
      rw [hBdef]; conv_lhs => rw [hspecR]
      simp only [Matrix.mul_assoc]
    rw [e1, Matrix.trace_mul_comm]
    have e2 : Uᴴ * (V * Matrix.diagonal (fun j => ((mu j : ℝ) : ℂ)) * Vᴴ * U
            * Matrix.diagonal (fun i => ((fl i : ℝ) : ℂ)))
        = W * Matrix.diagonal (fun j => ((mu j : ℝ) : ℂ)) * Wᴴ
            * Matrix.diagonal (fun i => ((fl i : ℝ) : ℂ)) := by
      rw [hWh, hWdef]; simp only [Matrix.mul_assoc]
    rw [e2, trace_W_diag]
    have e3 : ∀ i : Fin m,
        (∑ j, ((mu j : ℝ) : ℂ) * (W i j * star (W i j))) * ((fl i : ℝ) : ℂ)
          = ((a i * fl i : ℝ) : ℂ) := by
      intro i
      have e4 : ∀ j : Fin m, ((mu j : ℝ) : ℂ) * (W i j * star (W i j))
          = ((‖W i j‖ ^ 2 * mu j : ℝ) : ℂ) := by
        intro j; rw [mul_star_self_ofReal]; push_cast; ring
      rw [Finset.sum_congr rfl (fun j (_ : j ∈ Finset.univ) => e4 j), ← Complex.ofReal_sum,
        ← ha i, ← Complex.ofReal_mul]
    rw [Finset.sum_congr rfl (fun i (_ : i ∈ Finset.univ) => e3 i), ← Complex.ofReal_sum,
      Complex.ofReal_re]
  -- Frobenius norm of the comparison operator
  have hfrobB : ∑ i, ∑ j, ‖B i j‖ ^ 2 = ∑ i, (fl i) ^ 2 := by
    rw [sum_normSq_eq_trace B]
    conv_lhs => rw [hBdef, conj_diag_conjTranspose U fl]
    rw [← hBdef, hBdef, conj_diag_mul U hUU, trace_diag_conj U hUU]
    have e : ∀ i : Fin m, ((fl i : ℝ) : ℂ) * ((fl i : ℝ) : ℂ) = (((fl i) ^ 2 : ℝ) : ℂ) := by
      intro i; push_cast; ring
    rw [Finset.sum_congr rfl (fun i (_ : i ∈ Finset.univ) => e i), ← Complex.ofReal_sum,
      Complex.ofReal_re]
  have hBbound : Real.sqrt (∑ i, ∑ j, ‖B i j‖ ^ 2) ≤ Real.sqrt m * k := by
    rw [hfrobB]
    have hle : ∑ i, (fl i) ^ 2 ≤ (m : ℝ) * k ^ 2 := by
      calc ∑ i, (fl i) ^ 2 ≤ ∑ _i : Fin m, k ^ 2 := by
            refine Finset.sum_le_sum fun i _ => ?_
            have h := hfl_abs i
            nlinarith [abs_nonneg (fl i), sq_abs (fl i)]
        _ = (m : ℝ) * k ^ 2 := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have he : Real.sqrt m * k = Real.sqrt ((m : ℝ) * k ^ 2) := by
      rw [Real.sqrt_mul (Nat.cast_nonneg m), Real.sqrt_sq hk0]
    rw [he]
    exact Real.sqrt_le_sqrt hle
  -- Klein's inequality
  have hklein : ∑ i, a i * Real.logb 2 (lam i) ≤ ∑ j, mu j * Real.logb 2 (mu j) := by
    have h := klein_sum_logb lam mu (fun i j => ‖W i j‖ ^ 2) hlam_pos hmu_nn
      (fun i j => sq_nonneg _) (fun j => col_sum_normSq W hWW j)
      (fun i => row_sum_normSq W hWW' i) hlam1 hmu1
    refine le_trans (le_of_eq ?_) h
    exact Finset.sum_congr rfl fun i _ => by rw [ha i]
  -- combine
  have hmain : vnEntropy rho - vnEntropy sig ≤ ((sig - rho) * B).trace.re := by
    have hsub : ((sig - rho) * B).trace.re = (sig * B).trace.re - (rho * B).trace.re := by
      rw [Matrix.sub_mul, Matrix.trace_sub, Complex.sub_re]
    have e3 : ∑ i, lam i * fl i = (∑ i, lam i * Real.logb 2 (lam i)) + k := by
      rw [Finset.sum_congr rfl (fun i (_ : i ∈ Finset.univ) => by
        rw [hfl i]; ring : ∀ i ∈ Finset.univ,
          lam i * fl i = lam i * Real.logb 2 (lam i) + lam i * k)]
      rw [Finset.sum_add_distrib, ← Finset.sum_mul, hlam1, one_mul]
    have e4 : ∑ i, a i * fl i = (∑ i, a i * Real.logb 2 (lam i)) + k := by
      rw [Finset.sum_congr rfl (fun i (_ : i ∈ Finset.univ) => by
        rw [hfl i]; ring : ∀ i ∈ Finset.univ,
          a i * fl i = a i * Real.logb 2 (lam i) + a i * k)]
      rw [Finset.sum_add_distrib, ← Finset.sum_mul, ha1, one_mul]
    rw [hsub, htrS, htrR, hHr, hHs, e3, e4]
    linarith [hklein]
  have hCS := norm_trace_mul_le (sig - rho) B
  have hfr := frob_le_traceNorm (sig - rho)
  have hre : ((sig - rho) * B).trace.re ≤ ‖((sig - rho) * B).trace‖ :=
    le_trans (le_abs_self _) (Complex.abs_re_le_norm _)
  have hprod : Real.sqrt (∑ i, ∑ j, ‖(sig - rho) i j‖ ^ 2)
      * Real.sqrt (∑ i, ∑ j, ‖B i j‖ ^ 2)
      ≤ SuperaddPerm.traceNorm (sig - rho) * (Real.sqrt m * k) :=
    mul_le_mul hfr hBbound (Real.sqrt_nonneg _) (traceNorm_nonneg _)
  have : Real.sqrt m * k * SuperaddPerm.traceNorm (sig - rho)
      = SuperaddPerm.traceNorm (sig - rho) * (Real.sqrt m * k) := by ring
  linarith [hmain, hre, hCS, hprod]

lemma eig_le_one {A : Matrix (Fin m) (Fin m) ℂ} (hA : A.PosSemidef) (htr : A.trace = 1)
    (i : Fin m) : hA.1.eigenvalues i ≤ 1 := by
  calc hA.1.eigenvalues i ≤ ∑ j, hA.1.eigenvalues j :=
        Finset.single_le_sum (fun j _ => hA.eigenvalues_nonneg j) (Finset.mem_univ i)
    _ = 1 := eig_sum_one hA.1 htr

lemma minEig_le {A : Matrix (Fin m) (Fin m) ℂ} (hA : A.IsHermitian) [NeZero m] (i : Fin m) :
    SutterCapApprox.minEig A ≤ hA.eigenvalues i := by
  unfold SutterCapApprox.minEig
  rw [dif_pos hA]
  exact Finite.ciInf_le _ i

theorem claim_F_3' (hm : 1 ≤ m) (ρ1 ρ2 : Matrix (Fin m) (Fin m) ℂ)
    (h1 : SuperaddPerm.IsDensity ρ1) (h2 : SuperaddPerm.IsDensity ρ2)
    (hc : 0 < min (SutterCapApprox.minEig ρ1) (SutterCapApprox.minEig ρ2)) :
    |vnEntropy ρ1 - vnEntropy ρ2| ≤
      Real.sqrt m * Real.logb 2 (max (1 / (min (SutterCapApprox.minEig ρ1)
          (SutterCapApprox.minEig ρ2) * Real.exp 1)) (Real.exp 1))
        * SuperaddPerm.traceNorm (ρ1 - ρ2) := by
  classical
  have hNZ : NeZero m := ⟨by omega⟩
  set c : ℝ := min (SutterCapApprox.minEig ρ1) (SutterCapApprox.minEig ρ2) with hcdef
  have hcs1 : ∀ i, c ≤ h1.1.1.eigenvalues i := fun i =>
    le_trans (min_le_left _ _) (minEig_le h1.1.1 i)
  have hcs2 : ∀ i, c ≤ h2.1.1.eigenvalues i := fun i =>
    le_trans (min_le_right _ _) (minEig_le h2.1.1 i)
  have hc1 : c ≤ 1 := le_trans (hcs1 ⟨0, by omega⟩) (eig_le_one h1.1 h1.2 _)
  have hneg : SuperaddPerm.traceNorm (ρ2 - ρ1) = SuperaddPerm.traceNorm (ρ1 - ρ2) := by
    rw [← traceNorm_neg (ρ1 - ρ2), neg_sub]
  have bA := entropy_diff_le hm ρ1 ρ2 h1.1.1 h2.1.1 h1.1 h2.1 h1.2 h2.2 c hc hcs2
  have bB := entropy_diff_le hm ρ2 ρ1 h2.1.1 h1.1.1 h2.1 h1.1 h2.2 h1.2 c hc hcs1
  rw [hneg] at bA
  have hk := k_le_bound c hc hc1
  have htn : 0 ≤ SuperaddPerm.traceNorm (ρ1 - ρ2) := traceNorm_nonneg _
  have hsq : 0 ≤ Real.sqrt m := Real.sqrt_nonneg _
  have hstep : Real.sqrt m * (-Real.logb 2 c / 2) * SuperaddPerm.traceNorm (ρ1 - ρ2)
      ≤ Real.sqrt m * Real.logb 2 (max (1 / (c * Real.exp 1)) (Real.exp 1))
        * SuperaddPerm.traceNorm (ρ1 - ρ2) := by
    have h := mul_le_mul_of_nonneg_left hk hsq
    exact mul_le_mul_of_nonneg_right h htn
  rw [abs_le]
  exact ⟨by linarith, by linarith⟩

end F3

namespace L310

open Matrix
open ShadowTomography.QuantumLB (vnEntropy)
open SutterCapApprox
open scoped ComplexOrder

variable {M : ℕ}

lemma minEig_nonneg [NeZero M] {A : Matrix (Fin M) (Fin M) ℂ} (hA : A.PosSemidef) :
    0 ≤ SutterCapApprox.minEig A := by
  unfold SutterCapApprox.minEig
  rw [dif_pos hA.1]
  exact le_ciInf fun i => hA.eigenvalues_nonneg i

lemma logb_max_mono {γ c : ℝ} (hγ : 0 < γ) (hγc : γ ≤ c) :
    Real.logb 2 (max (1 / (c * Real.exp 1)) (Real.exp 1))
      ≤ Real.logb 2 (max (1 / (γ * Real.exp 1)) (Real.exp 1)) := by
  have hc : 0 < c := lt_of_lt_of_le hγ hγc
  have h1 : 1 / (c * Real.exp 1) ≤ 1 / (γ * Real.exp 1) :=
    one_div_le_one_div_of_le (by positivity)
      (mul_le_mul_of_nonneg_right hγc (Real.exp_pos 1).le)
  refine Real.logb_le_logb_of_le (by norm_num) ?_ (max_le_max h1 le_rfl)
  exact lt_of_lt_of_le (Real.exp_pos 1) (le_max_right _ _)

/-- `γ = inf_{x ∈ R} min spec ρ_x` is a lower bound on each `min spec ρ_x`. -/
lemma gammaR_le [NeZero M] {R : Set ℝ} {ρ : ℝ → Matrix (Fin M) (Fin M) ℂ}
    (hρ : ∀ x ∈ R, SuperaddPerm.IsDensity (ρ x)) {x : ℝ} (hx : x ∈ R) :
    SutterCapApprox.gammaR ρ R ≤ SutterCapApprox.minEig (ρ x) := by
  unfold SutterCapApprox.gammaR
  refine csInf_le ⟨0, ?_⟩ ⟨x, hx, rfl⟩
  rintro y ⟨z, hz, rfl⟩
  exact minEig_nonneg (hρ z hz).1

/-- Trace pairing against a Frobenius-bounded Hermitian matrix. -/
lemma trace_pairing_bound (C lam : Matrix (Fin M) (Fin M) ℂ) (r : ℝ)
    (hlam : SutterCapApprox.frobNorm lam ≤ r) :
    |(C * lam).trace.re| ≤ SuperaddPerm.traceNorm C * r := by
  have h1 : |(C * lam).trace.re| ≤ ‖(C * lam).trace‖ := Complex.abs_re_le_norm _
  have h2 := F3.norm_trace_mul_le C lam
  have h3 := F3.frob_le_traceNorm C
  have h4 : Real.sqrt (∑ i, ∑ j, ‖lam i j‖ ^ 2) ≤ r := by
    unfold SutterCapApprox.frobNorm at hlam; exact hlam
  have h5 : Real.sqrt (∑ i, ∑ j, ‖C i j‖ ^ 2) * Real.sqrt (∑ i, ∑ j, ‖lam i j‖ ^ 2)
      ≤ SuperaddPerm.traceNorm C * r :=
    mul_le_mul h3 h4 (Real.sqrt_nonneg _) (F3.traceNorm_nonneg C)
  linarith

theorem lemma_3_10' (hM : 1 ≤ M) (R : Set ℝ) (hRc : IsCompact R) (hR0 : R ⊆ Set.Ici 0)
    (hRne : R.Nonempty)
    (ρ : ℝ → Matrix (Fin M) (Fin M) ℂ) (hρ : ∀ x ∈ R, SuperaddPerm.IsDensity (ρ x))
    (hγ : 0 < SutterCapApprox.gammaR ρ R) (L : ℝ) (hL : 0 ≤ L)
    (hLip : ∀ x1 ∈ R, ∀ x2 ∈ R, SuperaddPerm.traceNorm (ρ x1 - ρ x2) ≤ L * |x1 - x2|) :
    ∀ lam ∈ SutterCapApprox.LamBall M (SutterCapApprox.lamRadius M (SutterCapApprox.gammaR ρ R)),
      ∀ x1 ∈ R, ∀ x2 ∈ R,
      |((ρ x1 * lam).trace.re - vnEntropy (ρ x1)) - ((ρ x2 * lam).trace.re - vnEntropy (ρ x2))|
        ≤ SutterCapApprox.lipF M (SutterCapApprox.gammaR ρ R) L * |x1 - x2| := by
  classical
  have hNZ : NeZero M := ⟨by omega⟩
  intro lam hlam x1 hx1 x2 hx2
  obtain ⟨hlamH, hlamF⟩ := hlam
  set γ : ℝ := SutterCapApprox.gammaR ρ R with hγdef
  set D : ℝ := SutterCapApprox.lamRadius M γ with hDdef
  set E : ℝ := Real.sqrt M * Real.logb 2 (max (1 / (γ * Real.exp 1)) (Real.exp 1)) with hEdef
  set T : ℝ := SuperaddPerm.traceNorm (ρ x1 - ρ x2) with hTdef
  have hT0 : 0 ≤ T := F3.traceNorm_nonneg _
  have hTL : T ≤ L * |x1 - x2| := hLip x1 hx1 x2 hx2
  -- the two states
  have hd1 := hρ x1 hx1
  have hd2 := hρ x2 hx2
  set c : ℝ := min (SutterCapApprox.minEig (ρ x1)) (SutterCapApprox.minEig (ρ x2)) with hcdef
  have hγc : γ ≤ c :=
    le_min (gammaR_le hρ hx1) (gammaR_le hρ hx2)
  have hc : 0 < c := lt_of_lt_of_le hγ hγc
  -- entropy term
  have hent : |vnEntropy (ρ x1) - vnEntropy (ρ x2)| ≤ E * T := by
    have h := F3.claim_F_3' hM (ρ x1) (ρ x2) hd1 hd2 (by rw [← hcdef]; exact hc)
    rw [← hcdef] at h
    refine h.trans ?_
    have hmono := logb_max_mono hγ hγc
    have hsq : (0:ℝ) ≤ Real.sqrt M := Real.sqrt_nonneg _
    have := mul_le_mul_of_nonneg_left hmono hsq
    rw [hEdef]
    exact mul_le_mul_of_nonneg_right this hT0
  -- trace term
  have htrace : |(ρ x1 * lam).trace.re - (ρ x2 * lam).trace.re| ≤ D * T := by
    have e : (ρ x1 * lam).trace.re - (ρ x2 * lam).trace.re = ((ρ x1 - ρ x2) * lam).trace.re := by
      rw [Matrix.sub_mul, Matrix.trace_sub, Complex.sub_re]
    rw [e]
    have := trace_pairing_bound (ρ x1 - ρ x2) lam D hlamF
    rw [← hTdef] at this
    linarith [this, mul_comm T D]
  -- combine
  have hDE0 : 0 ≤ D + E := by
    have hD0 : 0 ≤ D := by
      rw [hDdef]
      unfold SutterCapApprox.lamRadius
      have : (1:ℝ) ≤ max γ⁻¹ (Real.exp 1) :=
        le_trans (by linarith [Real.add_one_le_exp (1:ℝ)]) (le_max_right _ _)
      have := Real.logb_nonneg (b := 2) (by norm_num) this
      positivity
    have hE0 : 0 ≤ E := by
      rw [hEdef]
      have : (1:ℝ) ≤ max (1 / (γ * Real.exp 1)) (Real.exp 1) :=
        le_trans (by linarith [Real.add_one_le_exp (1:ℝ)]) (le_max_right _ _)
      have := Real.logb_nonneg (b := 2) (by norm_num) this
      positivity
    linarith
  have hlipF : SutterCapApprox.lipF M γ L = L * (D + E) := by
    rw [hDdef, hEdef]
    unfold SutterCapApprox.lipF SutterCapApprox.lamRadius
    ring
  rw [hlipF]
  have hstep : |((ρ x1 * lam).trace.re - vnEntropy (ρ x1))
      - ((ρ x2 * lam).trace.re - vnEntropy (ρ x2))| ≤ (D + E) * T := by
    have e : ((ρ x1 * lam).trace.re - vnEntropy (ρ x1))
        - ((ρ x2 * lam).trace.re - vnEntropy (ρ x2))
        = ((ρ x1 * lam).trace.re - (ρ x2 * lam).trace.re)
          - (vnEntropy (ρ x1) - vnEntropy (ρ x2)) := by ring
    rw [e]
    refine le_trans (abs_sub _ _) ?_
    linarith [htrace, hent]
  refine hstep.trans ?_
  calc (D + E) * T ≤ (D + E) * (L * |x1 - x2|) := mul_le_mul_of_nonneg_left hTL hDE0
    _ = L * (D + E) * |x1 - x2| := by ring

end L310

theorem solution {M : ℕ} (hM : 1 ≤ M) (R : Set ℝ) (hRc : IsCompact R) (hR0 : R ⊆ Set.Ici 0)
    (hRne : R.Nonempty)
    (ρ : ℝ → Matrix (Fin M) (Fin M) ℂ) (hρ : ∀ x ∈ R, SuperaddPerm.IsDensity (ρ x))
    (hγ : 0 < SutterCapApprox.gammaR ρ R) (L : ℝ) (hL : 0 ≤ L)
    (hLip : ∀ x1 ∈ R, ∀ x2 ∈ R, SuperaddPerm.traceNorm (ρ x1 - ρ x2) ≤ L * |x1 - x2|) :
    ∀ lam ∈ SutterCapApprox.LamBall M (SutterCapApprox.lamRadius M (SutterCapApprox.gammaR ρ R)),
      ∀ x1 ∈ R, ∀ x2 ∈ R,
      |((ρ x1 * lam).trace.re - ShadowTomography.QuantumLB.vnEntropy (ρ x1))
          - ((ρ x2 * lam).trace.re - ShadowTomography.QuantumLB.vnEntropy (ρ x2))|
        ≤ SutterCapApprox.lipF M (SutterCapApprox.gammaR ρ R) L * |x1 - x2| :=
  L310.lemma_3_10' hM R hRc hR0 hRne ρ hρ hγ L hL hLip
