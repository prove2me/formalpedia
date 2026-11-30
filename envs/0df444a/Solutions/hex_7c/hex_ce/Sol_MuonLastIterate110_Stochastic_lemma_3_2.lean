-- Prove2me | solution 1 for MuonLastIterate110.Stochastic.lemma_3_2
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T05:26:27.953528+00:00
-- url     : https://prove2.me/submissions/76a516cf-a815-4d8a-9713-60c43d089cec

import Mathlib
import Definitions.hex_af.hex_fd.Def_MuonLastIterate110_Stochastic_Muon

namespace MuonLastIterate110.Stochastic.L32

open MuonLastIterate110.Stochastic

noncomputable def Qf : ℕ → ℝ → ℝ
  | 0 => fun _ => 1
  | j + 1 => fun x => Qf j x * (nsA + nsB * x * Qf j x ^ 2 + nsC * x ^ 2 * Qf j x ^ 4)

lemma Qf_succ (j : ℕ) (x : ℝ) :
    Qf (j + 1) x = Qf j x * (nsA + nsB * x * Qf j x ^ 2 + nsC * x ^ 2 * Qf j x ^ 4) := rfl

lemma Qf_cont (j : ℕ) : Continuous (Qf j) := by
  induction j with
  | zero => exact continuous_const
  | succ j ih =>
    have : Qf (j + 1) = fun x => Qf j x * (nsA + nsB * x * Qf j x ^ 2 + nsC * x ^ 2 * Qf j x ^ 4) := rfl
    rw [this]; fun_prop

lemma Qf_zero (j : ℕ) : Qf j 0 = nsA ^ j := by
  induction j with
  | zero => simp [Qf]
  | succ j ih => rw [Qf_succ, ih]; ring

lemma phi_eq (j : ℕ) (s : ℝ) : phi j s = s * Qf j (s ^ 2) := by
  induction j with
  | zero => simp [phi, Qf]
  | succ j ih =>
    simp only [phi] at ih ⊢
    rw [Function.iterate_succ_apply', ih, Qf_succ, P]; ring

lemma q_eq (J : ℕ) (s : ℝ) (hs : 0 ≤ s) : q J s = Qf J (s ^ 2) := by
  unfold q
  split_ifs with h
  · rw [phi_eq]; field_simp
  · have : s = 0 := le_antisymm (not_lt.1 h) hs
    subst this; simp [Qf_zero]

lemma P_pos (s : ℝ) (hs : 0 < s) : 0 < P s := by
  have h : 0 < 3.4445 + -4.7750 * s^2 + 2.0315 * (s^2)^2 := by nlinarith [sq_nonneg (s^2 - 1.175)]
  have : P s = s * (3.4445 + -4.7750 * s^2 + 2.0315 * (s^2)^2) := by
    simp only [P, nsA, nsB, nsC]; ring
  rw [this]; positivity

lemma P_le (s : ℝ) (h0 : 0 ≤ s) (h1 : s ≤ 1.25) : P s ≤ 1.25 := by
  simp only [P, nsA, nsB, nsC]
  nlinarith [sq_nonneg (s - 0.5545), sq_nonneg (s^2 - 0.3075), mul_nonneg h0 (sq_nonneg (s - 0.5545)),
    mul_nonneg h0 (sq_nonneg (s^2-1.0335)), mul_nonneg (sub_nonneg.2 h1) h0,
    mul_nonneg (mul_nonneg h0 h0) (sq_nonneg (s - 0.5545))]

lemma phi_mem (j : ℕ) (s : ℝ) (h0 : 0 < s) (h1 : s ≤ 1) : 0 < phi j s ∧ phi j s ≤ 1.25 := by
  induction j with
  | zero => simp [phi]; constructor <;> [exact h0; linarith]
  | succ j ih =>
    have e : phi (j + 1) s = P (phi j s) := by simp only [phi]; rw [Function.iterate_succ_apply']
    rw [e]; exact ⟨P_pos _ ih.1, P_le _ ih.1.le ih.2⟩

lemma q_pos (J : ℕ) (s : ℝ) (h0 : 0 ≤ s) (h1 : s ≤ 1) : 0 < q J s := by
  unfold q
  split_ifs with h
  · exact div_pos (phi_mem J s h (h1)).1 h
  · have : (0:ℝ) < nsA := by norm_num [nsA]
    positivity

lemma image_eq (J : ℕ) : q J '' Set.Icc 0 1 = (fun s => Qf J (s ^ 2)) '' Set.Icc 0 1 :=
  Set.image_congr (fun s hs => q_eq J s hs.1)

lemma image_compact (J : ℕ) : IsCompact (q J '' Set.Icc 0 1) := by
  rw [image_eq]; exact isCompact_Icc.image (by have := Qf_cont J; fun_prop)

lemma image_ne (J : ℕ) : (q J '' Set.Icc 0 1).Nonempty := ⟨_, Set.mem_image_of_mem _ (Set.left_mem_Icc.2 zero_le_one)⟩

lemma scalar_part (J : ℕ) :
    IsLeast (q J '' Set.Icc 0 1) (ellJ J) ∧ IsGreatest (q J '' Set.Icc 0 1) (uJ J) ∧
      0 < ellJ J ∧ ellJ J ≤ uJ J := by
  have h1 : IsLeast (q J '' Set.Icc 0 1) (ellJ J) := (image_compact J).isLeast_sInf (image_ne J)
  have h2 : IsGreatest (q J '' Set.Icc 0 1) (uJ J) := (image_compact J).isGreatest_sSup (image_ne J)
  refine ⟨h1, h2, ?_, h1.2 h2.1⟩
  obtain ⟨s, hs, e⟩ := h1.1
  rw [← e]; exact q_pos J s hs.1 hs.2

lemma ell_le_Qf (J : ℕ) (x : ℝ) (h0 : 0 ≤ x) (h1 : x ≤ 1) : ellJ J ≤ Qf J x ∧ Qf J x ≤ uJ J := by
  obtain ⟨h1', h2', -, -⟩ := scalar_part J
  have hm : Qf J x ∈ q J '' Set.Icc 0 1 := by
    refine ⟨Real.sqrt x, ⟨Real.sqrt_nonneg _, Real.sqrt_le_one.mpr h1⟩, ?_⟩
    rw [q_eq J _ (Real.sqrt_nonneg _), Real.sq_sqrt h0]
  exact ⟨h1'.2 hm, h2'.2 hm⟩

end MuonLastIterate110.Stochastic.L32
namespace MuonLastIterate110.Stochastic.L32M

open MuonLastIterate110.Stochastic Matrix

variable {m n : ℕ}

lemma ns_diag (Y : Matrix (Fin m) (Fin n) ℝ) (d c : Fin m → ℝ) (h : Y * Yᵀ = diagonal d) :
    nsStep (diagonal c * Y) =
      diagonal (fun i => c i * (nsA + nsB * d i * c i ^ 2 + nsC * d i ^ 2 * c i ^ 4)) * Y := by
  have hZZ : (diagonal c * Y) * (diagonal c * Y)ᵀ = diagonal (fun i => c i ^ 2 * d i) := by
    rw [transpose_mul, diagonal_transpose,
      show diagonal c * Y * (Yᵀ * diagonal c) = diagonal c * (Y * Yᵀ) * diagonal c by
        simp [Matrix.mul_assoc], h, diagonal_mul_diagonal, diagonal_mul_diagonal]
    congr 1; funext i; ring
  unfold nsStep
  rw [hZZ, sq, diagonal_mul_diagonal, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
    diagonal_mul_diagonal, diagonal_mul_diagonal]
  ext i k
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.diagonal_mul, smul_eq_mul]
  ring

lemma ns_iter_diag (Y : Matrix (Fin m) (Fin n) ℝ) (d : Fin m → ℝ) (h : Y * Yᵀ = diagonal d)
    (j : ℕ) : nsStep^[j] Y = diagonal (fun i => L32.Qf j (d i)) * Y := by
  induction j with
  | zero => simp [L32.Qf]
  | succ j ih =>
    rw [Function.iterate_succ_apply', ih, ns_diag Y d _ h]
    congr 2

lemma ns_orth (O : Matrix (Fin m) (Fin m) ℝ) (hO : Oᵀ * O = 1) (Z : Matrix (Fin m) (Fin n) ℝ) :
    nsStep (O * Z) = O * nsStep Z := by
  have hO' : ∀ X : Matrix (Fin m) (Fin n) ℝ, Oᵀ * (O * X) = X := fun X => by
    rw [← Matrix.mul_assoc, hO, Matrix.one_mul]
  unfold nsStep
  simp only [transpose_mul, sq, Matrix.mul_assoc, hO', Matrix.mul_add, Matrix.mul_smul]

lemma ns_iter_orth (O : Matrix (Fin m) (Fin m) ℝ) (hO : Oᵀ * O = 1) (Z : Matrix (Fin m) (Fin n) ℝ)
    (j : ℕ) : nsStep^[j] (O * Z) = O * nsStep^[j] Z := by
  induction j with
  | zero => rfl
  | succ j ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, ns_orth O hO]

lemma tr_conj (O : Matrix (Fin m) (Fin m) ℝ) (hO : Oᵀ * O = 1) (X W : Matrix (Fin m) (Fin n) ℝ) :
    trace ((O * X) * (O * W)ᵀ) = trace (X * Wᵀ) := by
  rw [transpose_mul, show O * X * (Wᵀ * Oᵀ) = O * (X * Wᵀ * Oᵀ) by simp [Matrix.mul_assoc],
    trace_mul_comm, Matrix.mul_assoc, hO, Matrix.mul_one]

lemma key (J : ℕ) (Z : Matrix (Fin m) (Fin n) ℝ) :
    ∃ d : Fin m → ℝ, (∀ i, 0 ≤ d i) ∧ ∑ i, d i = trace (Z * Zᵀ) ∧
      trace (nsStep^[J] Z * (nsStep^[J] Z)ᵀ) = ∑ i, L32.Qf J (d i) ^ 2 * d i ∧
      trace (Z * (nsStep^[J] Z)ᵀ) = ∑ i, L32.Qf J (d i) * d i := by
  have hA : (Z * Zᵀ).IsHermitian := by
    have := isHermitian_mul_conjTranspose_self Z
    simpa [conjTranspose_eq_transpose_of_trivial] using this
  set U : Matrix (Fin m) (Fin m) ℝ := (hA.eigenvectorUnitary : Matrix (Fin m) (Fin m) ℝ) with hU
  have hsU : star U = Uᵀ := by rw [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial]
  have h1 : Uᵀ * U = 1 := by rw [← hsU, hU]; exact Unitary.coe_star_mul_self _
  have h2 : U * Uᵀ = 1 := by rw [← hsU, hU]; exact Unitary.coe_mul_star_self _
  have hD := hA.conjStarAlgAut_star_eigenvectorUnitary
  rw [Unitary.conjStarAlgAut_star_apply] at hD
  set d := hA.eigenvalues
  have hY : (Uᵀ * Z) * (Uᵀ * Z)ᵀ = diagonal d := by
    rw [transpose_mul, transpose_transpose, ← hsU]
    convert hD using 1
    · simp [Matrix.mul_assoc, hU]
    · congr 1
  have hZ : Z = U * (Uᵀ * Z) := by rw [← Matrix.mul_assoc, h2, Matrix.one_mul]
  have hit : nsStep^[J] Z = U * (diagonal (fun i => L32.Qf J (d i)) * (Uᵀ * Z)) := by
    conv_lhs => rw [hZ]
    rw [ns_iter_orth U h1, ns_iter_diag _ d hY]
  have hd0 : ∀ i, 0 ≤ d i := by
    intro i
    have := congrFun (congrFun hY i) i
    rw [diagonal_apply_eq] at this
    rw [← this, mul_apply]
    exact Finset.sum_nonneg (fun k _ => by rw [transpose_apply]; exact mul_self_nonneg _)
  refine ⟨d, hd0, ?_, ?_, ?_⟩
  · conv_rhs => rw [hZ]
    rw [tr_conj U h1, hY, trace_diagonal]
  · rw [hit, tr_conj U h1, transpose_mul, ← Matrix.mul_assoc, Matrix.mul_assoc _ (Uᵀ * Z),
      hY, diagonal_transpose, diagonal_mul_diagonal, diagonal_mul_diagonal, trace_diagonal]
    congr 1; funext i; ring
  · rw [hit]; nth_rewrite 1 [hZ]
    rw [tr_conj U h1, transpose_mul, ← Matrix.mul_assoc, hY, diagonal_transpose,
      diagonal_mul_diagonal, trace_diagonal]
    congr 1; funext i; ring

end MuonLastIterate110.Stochastic.L32M

namespace MuonLastIterate110.Stochastic.L32F

open MuonLastIterate110.Stochastic Matrix
open scoped RealInnerProductSpace

variable {m n : ℕ}

lemma inner_ofMat (X Y : Matrix (Fin m) (Fin n) ℝ) : ⟪ofMat X, ofMat Y⟫ = trace (X * Yᵀ) := by
  simp only [ofMat, PiLp.inner_apply, trace, diag, mul_apply, transpose_apply,
    Fintype.sum_prod_type]
  refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_))
  simp [mul_comm]

lemma norm_sq_ofMat (X : Matrix (Fin m) (Fin n) ℝ) : ‖ofMat X‖ ^ 2 = trace (X * Xᵀ) := by
  rw [← real_inner_self_eq_norm_sq, inner_ofMat]

lemma ofMat_toMat (X : Mat m n) : ofMat (toMat X) = X := rfl

theorem main (J : ℕ) (hJ : 1 ≤ J) :
    (IsLeast (q J '' Set.Icc 0 1) (ellJ J) ∧ IsGreatest (q J '' Set.Icc 0 1) (uJ J) ∧
      0 < ellJ J ∧ ellJ J ≤ uJ J) ∧
    ∀ (m n : ℕ) (ε : ℝ), 0 ≤ ε → ∀ N : Mat m n,
      ellJ J * (‖N‖ / (‖N‖ + ε)) ≤ ‖Phi J ε N‖ ∧
      ‖Phi J ε N‖ ≤ uJ J * (‖N‖ / (‖N‖ + ε)) ∧
      uJ J * (‖N‖ / (‖N‖ + ε)) ≤ uJ J ∧
      ellJ J * (‖N‖ ^ 2 / (‖N‖ + ε)) ≤ ⟪N, Phi J ε N⟫ ∧
      (0 < ε → ε / uJ J * ‖Phi J ε N‖ ^ 2 ≤ ⟪N, Phi J ε N⟫) := by
  have hsc := L32.scalar_part J
  refine ⟨hsc, ?_⟩
  obtain ⟨-, -, hl0, hlu⟩ := hsc
  have hu0 : 0 < uJ J := hl0.trans_le hlu
  intro m n ε hε N
  set R := ‖N‖ with hR
  have hR0 : 0 ≤ R := norm_nonneg _
  set X : Mat m n := (R + ε)⁻¹ • N with hX
  set ρ := R / (R + ε) with hρ
  have hρ0 : 0 ≤ ρ := div_nonneg hR0 (by linarith)
  have hρ1 : ρ ≤ 1 := div_le_one_of_le₀ (by linarith) (by linarith)
  have hXn : ‖X‖ = ρ := by
    rw [hX, norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.2 (by linarith)), hρ,
      div_eq_inv_mul]
  obtain ⟨d, hd0, hsd, hnorm, hinn⟩ := L32M.key J (toMat X)
  have hPhi : Phi J ε N = ofMat (nsStep^[J] (toMat X)) := rfl
  have hsd' : ∑ i, d i = ρ ^ 2 := by rw [hsd, ← norm_sq_ofMat, ofMat_toMat, hXn]
  have hPn : ‖Phi J ε N‖ ^ 2 = ∑ i, L32.Qf J (d i) ^ 2 * d i := by rw [hPhi, norm_sq_ofMat, hnorm]
  have hXP : ⟪X, Phi J ε N⟫ = ∑ i, L32.Qf J (d i) * d i := by
    have := inner_ofMat (toMat X) (nsStep^[J] (toMat X))
    rw [ofMat_toMat] at this
    rw [hPhi, this, hinn]
  have hd1 : ∀ i, d i ≤ 1 := fun i => by
    have : d i ≤ ∑ j, d j := Finset.single_le_sum (fun j _ => hd0 j) (Finset.mem_univ i)
    nlinarith
  have hc := fun i => L32.ell_le_Qf J (d i) (hd0 i) (hd1 i)
  set c := fun i => L32.Qf J (d i) with hcdef
  have hlow2 : (ellJ J * ρ) ^ 2 ≤ ‖Phi J ε N‖ ^ 2 := by
    rw [hPn, mul_pow, ← hsd', Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ hl0.le (hc i).1 2) (hd0 i)
  have hup2 : ‖Phi J ε N‖ ^ 2 ≤ (uJ J * ρ) ^ 2 := by
    rw [hPn, mul_pow, ← hsd', Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (hl0.le.trans (hc i).1) (hc i).2 2) (hd0 i)
  have hXPl : ellJ J * ρ ^ 2 ≤ ⟪X, Phi J ε N⟫ := by
    rw [hXP, ← hsd', Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hc i).1 (hd0 i)
  have hXPs : ‖Phi J ε N‖ ^ 2 ≤ uJ J * ⟪X, Phi J ε N⟫ := by
    rw [hXP, hPn, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    have h0 : 0 ≤ L32.Qf J (d i) := hl0.le.trans (hc i).1
    have := mul_le_mul_of_nonneg_left (hc i).2 h0
    nlinarith [hd0 i]
  refine ⟨?_, ?_, mul_le_of_le_one_right hu0.le hρ1, ?_, ?_⟩
  · exact (pow_le_pow_iff_left₀ (by positivity) (norm_nonneg _) two_ne_zero).1 hlow2
  · exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 hup2
  · rcases eq_or_lt_of_le (show 0 ≤ R + ε by linarith) with h | h
    · rw [← h, div_zero, mul_zero]
      have : R = 0 := by linarith
      have hN : N = 0 := norm_eq_zero.1 this
      rw [hN, inner_zero_left]
    · have hN : N = (R + ε) • X := by rw [hX, smul_smul, mul_inv_cancel₀ h.ne', one_smul]
      have hin : ⟪N, Phi J ε N⟫ = (R + ε) * ⟪X, Phi J ε N⟫ := by
        rw [← real_inner_smul_left, ← hN]
      rw [hin]
      have e : ellJ J * (R ^ 2 / (R + ε)) = (R + ε) * (ellJ J * ρ ^ 2) := by
        rw [hρ]; field_simp
      rw [e]; exact mul_le_mul_of_nonneg_left hXPl h.le
  · intro hεp
    have h : 0 < R + ε := by linarith
    have hN : N = (R + ε) • X := by rw [hX, smul_smul, mul_inv_cancel₀ h.ne', one_smul]
    have hin : ⟪N, Phi J ε N⟫ = (R + ε) * ⟪X, Phi J ε N⟫ := by
      rw [← real_inner_smul_left, ← hN]
    rw [hin]
    have h1 : ε / uJ J * ‖Phi J ε N‖ ^ 2 ≤ ε / uJ J * (uJ J * ⟪X, Phi J ε N⟫) :=
      mul_le_mul_of_nonneg_left hXPs (by positivity)
    have h2 : ε / uJ J * (uJ J * ⟪X, Phi J ε N⟫) = ε * ⟪X, Phi J ε N⟫ := by
      field_simp
    have h3 : 0 ≤ ⟪X, Phi J ε N⟫ := le_trans (by positivity) hXPl
    nlinarith

end MuonLastIterate110.Stochastic.L32F

open MuonLastIterate110.Stochastic
open scoped RealInnerProductSpace

theorem solution (J : ℕ) (hJ : 1 ≤ J) :
    (IsLeast (q J '' Set.Icc 0 1) (ellJ J) ∧ IsGreatest (q J '' Set.Icc 0 1) (uJ J) ∧
      0 < ellJ J ∧ ellJ J ≤ uJ J) ∧
    ∀ (m n : ℕ) (ε : ℝ), 0 ≤ ε → ∀ N : Mat m n,
      ellJ J * (‖N‖ / (‖N‖ + ε)) ≤ ‖Phi J ε N‖ ∧
      ‖Phi J ε N‖ ≤ uJ J * (‖N‖ / (‖N‖ + ε)) ∧
      uJ J * (‖N‖ / (‖N‖ + ε)) ≤ uJ J ∧
      ellJ J * (‖N‖ ^ 2 / (‖N‖ + ε)) ≤ ⟪N, Phi J ε N⟫ ∧
      (0 < ε → ε / uJ J * ‖Phi J ε N‖ ^ 2 ≤ ⟪N, Phi J ε N⟫) :=
  MuonLastIterate110.Stochastic.L32F.main J hJ
