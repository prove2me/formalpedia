-- Prove2me | solution 1 for TDHamSim.OptimalQuery.proposition_7
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T22:03:19.750512+00:00
-- url     : https://prove2.me/submissions/fecf4a3b-02a9-4d07-a5df-624c47f46c6b

import Mathlib
import Definitions.hex_d2.hex_97.Def_TDHamSim_OptimalQuery_Reuse
import Theorems.hex_a4.hex_94.Thm_TDHamSim_OptimalQuery_lemma_4
import Theorems.hex_0c.hex_32.Thm_TDHamSim_QueryOptimal_proposition_7

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

open scoped Matrix.Norms.L2Operator
open TDHamSim.OptimalQuery
open TDHamSim.QueryOptimal

section comb

variable (q : ℕ) (hq : 1 ≤ q)

private noncomputable def S1 (N : ℕ) : ℝ :=
  ∑ j ∈ Finset.range (q + 1), bCoeff q j * (if N = 2 * j + 2 * q then 1 else 0)
private noncomputable def S2 (N : ℕ) : ℝ :=
  ∑ j ∈ Finset.range (q + 1), bCoeff q j * (if N = 2 * j then 1 else 0)

private lemma bCoeff_nonneg (j : ℕ) : 0 ≤ bCoeff q j := by
  unfold bCoeff; positivity

private lemma lambda_eq (N : ℕ) (hN : 1 ≤ N) :
    lambda q N = N * ((2 * q : ℝ)⁻¹ * (S1 q N - S2 q N)) := by
  unfold lambda eCoeff S1 S2
  congr 1
  rw [← mul_sub, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro j hj
  rw [Finset.mem_range] at hj
  split_ifs <;> first | (exfalso; omega) | ring

private lemma S1_zero (N : ℕ) (h : N < 2 * q) : S1 q N = 0 := by
  unfold S1
  apply Finset.sum_eq_zero
  intro j _
  have : N ≠ 2 * j + 2 * q := by omega
  simp [this]

private lemma S2_zero (N : ℕ) (h : 2 * q < N) : S2 q N = 0 := by
  unfold S2
  apply Finset.sum_eq_zero
  intro j hj
  rw [Finset.mem_range] at hj
  have : N ≠ 2 * j := by omega
  simp [this]

private lemma S1_nonneg (N : ℕ) : 0 ≤ S1 q N :=
  Finset.sum_nonneg (fun j _ => mul_nonneg (bCoeff_nonneg q j) (by split_ifs <;> norm_num))

private lemma S2_nonneg (N : ℕ) : 0 ≤ S2 q N :=
  Finset.sum_nonneg (fun j _ => mul_nonneg (bCoeff_nonneg q j) (by split_ifs <;> norm_num))

private lemma bCoeff_zero : bCoeff q 0 = (2 : ℝ) ^ (-(q : ℤ)) := by simp [bCoeff]
private lemma bCoeff_self : bCoeff q q = (2 : ℝ) ^ (-(q : ℤ)) := by simp [bCoeff]

include hq in
private lemma S_at (N : ℕ) : |S1 q N - S2 q N| =
    S1 q N + S2 q N - (if N = 2 * q then 2 * (2 : ℝ) ^ (-(q : ℤ)) else 0) := by
  rcases lt_trichotomy N (2 * q) with h | h | h
  · rw [S1_zero q N h, if_neg (by omega), zero_sub, abs_neg, abs_of_nonneg (S2_nonneg q N)]
    ring
  · subst h
    have h1 : S1 q (2 * q) = bCoeff q 0 := by
      unfold S1
      rw [Finset.sum_eq_single 0]
      · simp
      · intro j _ hj; have : 2 * q ≠ 2 * j + 2 * q := by omega
        rw [if_neg this, mul_zero]
      · simp
    have h2 : S2 q (2 * q) = bCoeff q q := by
      unfold S2
      rw [Finset.sum_eq_single q]
      · simp
      · intro j _ hj; have : 2 * q ≠ 2 * j := by omega
        rw [if_neg this, mul_zero]
      · simp
    rw [h1, h2, bCoeff_zero, bCoeff_self, if_pos rfl, sub_self, abs_zero]
    ring
  · rw [S2_zero q N h, if_neg (by omega), sub_zero, abs_of_nonneg (S1_nonneg q N)]
    ring

private lemma sum_b : ∑ j ∈ Finset.range (q + 1), bCoeff q j = 1 := by
  unfold bCoeff
  rw [← Finset.mul_sum]
  have : ∑ j ∈ Finset.range (q + 1), ((Nat.choose q j : ℕ) : ℝ) = 2 ^ q := by
    rw [← Nat.cast_sum, Nat.sum_range_choose]; push_cast; ring
  rw [this, zpow_neg, zpow_natCast, inv_mul_cancel₀ (by positivity)]

private lemma sum_jb : ∑ j ∈ Finset.range (q + 1), (j : ℝ) * bCoeff q j = q / 2 := by
  rcases Nat.eq_zero_or_pos q with h0 | hpos
  · subst h0; simp [bCoeff]
  unfold bCoeff
  have : ∑ j ∈ Finset.range (q + 1), (j : ℝ) * ((2 : ℝ) ^ (-(q : ℤ)) * (Nat.choose q j : ℝ)) =
      (2 : ℝ) ^ (-(q : ℤ)) * ∑ j ∈ Finset.range (q + 1), ((j * Nat.choose q j : ℕ) : ℝ) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro j _; push_cast; ring
  rw [this, ← Nat.cast_sum, Nat.sum_range_mul_choose]
  push_cast
  rw [zpow_neg, zpow_natCast]
  have hq1 : q = (q - 1) + 1 := by omega
  conv_rhs => rw [show (q : ℝ) / 2 = (q : ℝ) * 2 ^ (q - 1) / 2 ^ q by
    rw [hq1, pow_succ]; field_simp; simp]
  field_simp

/-- `∑_{r<4q} (r+1)·[r+1 = M] = M` for `1 ≤ M ≤ 4q`, and `0` for `M = 0`. -/
private lemma sum_pick (M : ℕ) (hM : M ≤ 4 * q) :
    ∑ r ∈ Finset.range (4 * q), ((r + 1 : ℕ) : ℝ) * (if r + 1 = M then 1 else 0) = M := by
  rcases Nat.eq_zero_or_pos M with h0 | hpos
  · subst h0; simp
  · rw [Finset.sum_eq_single (M - 1)]
    · rw [if_pos (by omega)]; push_cast
      rw [Nat.cast_sub hpos]; push_cast; ring
    · intro r _ hr
      rw [if_neg (by omega), mul_zero]
    · intro h; exfalso; apply h; rw [Finset.mem_range]; omega

include hq in
private lemma part_sum : ∑ r ∈ Finset.range (4 * q), lambda q (r + 1) = 1 := by
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq
  rw [Finset.sum_congr rfl (fun r _ => lambda_eq q (r + 1) (by omega))]
  unfold S1 S2
  simp_rw [← Finset.sum_sub_distrib, ← mul_sub, Finset.mul_sum]
  rw [Finset.sum_comm]
  have key : ∀ j ∈ Finset.range (q + 1),
      ∑ r ∈ Finset.range (4 * q), ((r + 1 : ℕ) : ℝ) * ((2 * q : ℝ)⁻¹ * (bCoeff q j *
        ((if r + 1 = 2 * j + 2 * q then 1 else 0) - (if r + 1 = 2 * j then 1 else 0)))) =
      bCoeff q j := by
    intro j hj
    rw [Finset.mem_range] at hj
    have e : ∀ r ∈ Finset.range (4 * q), ((r + 1 : ℕ) : ℝ) * ((2 * q : ℝ)⁻¹ * (bCoeff q j *
        ((if r + 1 = 2 * j + 2 * q then 1 else 0) - (if r + 1 = 2 * j then 1 else 0)))) =
        (2 * q : ℝ)⁻¹ * bCoeff q j * (((r + 1 : ℕ) : ℝ) * (if r + 1 = 2 * j + 2 * q then 1 else 0) -
          ((r + 1 : ℕ) : ℝ) * (if r + 1 = 2 * j then 1 else 0)) := by
      intro r _; ring
    rw [Finset.sum_congr rfl e, ← Finset.mul_sum, Finset.sum_sub_distrib,
      sum_pick q _ (by omega), sum_pick q _ (by omega)]
    push_cast
    field_simp
    ring
  rw [Finset.sum_congr rfl key, sum_b]

include hq in
private lemma part_norm : normalization q = 2 - (2 : ℝ) ^ (1 - (q : ℤ)) := by
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq
  unfold normalization
  have e : ∀ r ∈ Finset.range (4 * q), |lambda q (r + 1)| =
      ((r + 1 : ℕ) : ℝ) * (2 * q : ℝ)⁻¹ * (S1 q (r + 1) + S2 q (r + 1)) -
        ((r + 1 : ℕ) : ℝ) * (2 * q : ℝ)⁻¹ *
          (if r + 1 = 2 * q then 2 * (2 : ℝ) ^ (-(q : ℤ)) else 0) := by
    intro r _
    rw [lambda_eq q (r + 1) (by omega), abs_mul, abs_mul, S_at q hq,
      abs_of_nonneg (by positivity : (0 : ℝ) ≤ ((r + 1 : ℕ) : ℝ)),
      abs_of_nonneg (by positivity : (0 : ℝ) ≤ (2 * q : ℝ)⁻¹)]
    push_cast
    ring
  rw [Finset.sum_congr rfl e, Finset.sum_sub_distrib]
  -- the correction term
  have hcorr : ∑ r ∈ Finset.range (4 * q), ((r + 1 : ℕ) : ℝ) * (2 * q : ℝ)⁻¹ *
      (if r + 1 = 2 * q then 2 * (2 : ℝ) ^ (-(q : ℤ)) else 0) = 2 * (2 : ℝ) ^ (-(q : ℤ)) := by
    have e2 : ∀ r ∈ Finset.range (4 * q), ((r + 1 : ℕ) : ℝ) * (2 * q : ℝ)⁻¹ *
        (if r + 1 = 2 * q then 2 * (2 : ℝ) ^ (-(q : ℤ)) else 0) =
        (2 * q : ℝ)⁻¹ * (2 * (2 : ℝ) ^ (-(q : ℤ))) * (((r + 1 : ℕ) : ℝ) * (if r + 1 = 2 * q then 1 else 0)) := by
      intro r _; split_ifs <;> ring
    rw [Finset.sum_congr rfl e2, ← Finset.mul_sum, sum_pick q _ (by omega)]
    push_cast
    field_simp
  rw [hcorr]
  -- the main term
  have hmain : ∑ r ∈ Finset.range (4 * q), ((r + 1 : ℕ) : ℝ) * (2 * q : ℝ)⁻¹ *
      (S1 q (r + 1) + S2 q (r + 1)) = 2 := by
    unfold S1 S2
    simp_rw [← Finset.sum_add_distrib, Finset.mul_sum]
    rw [Finset.sum_comm]
    have key : ∀ j ∈ Finset.range (q + 1),
        ∑ r ∈ Finset.range (4 * q), ((r + 1 : ℕ) : ℝ) * (2 * q : ℝ)⁻¹ *
          (bCoeff q j * (if r + 1 = 2 * j + 2 * q then 1 else 0) +
            bCoeff q j * (if r + 1 = 2 * j then 1 else 0)) =
        (2 * q : ℝ)⁻¹ * bCoeff q j * ((2 * j + 2 * q : ℕ) + (2 * j : ℕ)) := by
      intro j hj
      rw [Finset.mem_range] at hj
      have e3 : ∀ r ∈ Finset.range (4 * q), ((r + 1 : ℕ) : ℝ) * (2 * q : ℝ)⁻¹ *
          (bCoeff q j * (if r + 1 = 2 * j + 2 * q then 1 else 0) +
            bCoeff q j * (if r + 1 = 2 * j then 1 else 0)) =
          (2 * q : ℝ)⁻¹ * bCoeff q j * (((r + 1 : ℕ) : ℝ) * (if r + 1 = 2 * j + 2 * q then 1 else 0) +
            ((r + 1 : ℕ) : ℝ) * (if r + 1 = 2 * j then 1 else 0)) := by
        intro r _; ring
      rw [Finset.sum_congr rfl e3, ← Finset.mul_sum, Finset.sum_add_distrib,
        sum_pick q _ (by omega), sum_pick q _ (by omega)]
    rw [Finset.sum_congr rfl key]
    have e4 : ∀ j ∈ Finset.range (q + 1), (2 * q : ℝ)⁻¹ * bCoeff q j * ((2 * j + 2 * q : ℕ) + (2 * j : ℕ)) =
        (2 * q : ℝ)⁻¹ * (4 * ((j : ℝ) * bCoeff q j) + 2 * q * bCoeff q j) := by
      intro j _; push_cast; ring
    rw [Finset.sum_congr rfl e4, ← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum,
      ← Finset.mul_sum, sum_jb, sum_b]
    field_simp
    ring
  rw [hmain]
  rw [show (1 : ℤ) - q = 1 + (-(q : ℤ)) by ring, zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_one]

end comb

section spectral
open Matrix

variable {ι : Type} [Fintype ι] [DecidableEq ι]

private lemma spec_eq (K : Matrix ι ι ℂ) (hK : K.IsHermitian) :
    K = (hK.eigenvectorUnitary : Matrix ι ι ℂ) * diagonal (RCLike.ofReal ∘ hK.eigenvalues) *
      star (hK.eigenvectorUnitary : Matrix ι ι ℂ) := by
  conv_lhs => rw [hK.spectral_theorem]
  simp

private lemma Q_mem (K : Matrix ι ι ℂ) (hK : K.IsHermitian) :
    (hK.eigenvectorUnitary : Matrix ι ι ℂ) ∈ unitary (Matrix ι ι ℂ) :=
  (hK.eigenvectorUnitary).2

private lemma Q_star_mul (K : Matrix ι ι ℂ) (hK : K.IsHermitian) :
    star (hK.eigenvectorUnitary : Matrix ι ι ℂ) * (hK.eigenvectorUnitary : Matrix ι ι ℂ) = 1 :=
  Unitary.star_mul_self_of_mem (Q_mem K hK)

private lemma Q_mul_star (K : Matrix ι ι ℂ) (hK : K.IsHermitian) :
    (hK.eigenvectorUnitary : Matrix ι ι ℂ) * star (hK.eigenvectorUnitary : Matrix ι ι ℂ) = 1 :=
  Unitary.mul_star_self_of_mem (Q_mem K hK)

variable (K : Matrix ι ι ℂ) (hK : K.IsHermitian)

private lemma cj_lin (a b : ℂ) :
    a • (1 : Matrix ι ι ℂ) + b • K = (hK.eigenvectorUnitary : Matrix ι ι ℂ) *
      diagonal (fun i => a + b * (hK.eigenvalues i : ℂ)) * star (hK.eigenvectorUnitary : Matrix ι ι ℂ) := by
  set Q := (hK.eigenvectorUnitary : Matrix ι ι ℂ)
  have hd : diagonal (fun i => a + b * (hK.eigenvalues i : ℂ)) =
      a • (1 : Matrix ι ι ℂ) + b • diagonal (RCLike.ofReal ∘ hK.eigenvalues) := by
    ext i j
    by_cases hij : i = j
    · subst hij; simp
    · simp [hij]
  rw [hd, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
    Q_mul_star K hK, Matrix.mul_smul, Matrix.smul_mul, ← spec_eq K hK]

private lemma cj_mul (v w : ι → ℂ) :
    ((hK.eigenvectorUnitary : Matrix ι ι ℂ) * diagonal v * star (hK.eigenvectorUnitary : Matrix ι ι ℂ)) *
      ((hK.eigenvectorUnitary : Matrix ι ι ℂ) * diagonal w * star (hK.eigenvectorUnitary : Matrix ι ι ℂ)) =
    (hK.eigenvectorUnitary : Matrix ι ι ℂ) * diagonal (fun i => v i * w i) *
      star (hK.eigenvectorUnitary : Matrix ι ι ℂ) := by
  set Q := (hK.eigenvectorUnitary : Matrix ι ι ℂ)
  have : Q * diagonal v * star Q * (Q * diagonal w * star Q) =
      Q * diagonal v * (star Q * Q) * diagonal w * star Q := by simp only [Matrix.mul_assoc]
  rw [this, Q_star_mul K hK, Matrix.mul_one, Matrix.mul_assoc Q, diagonal_mul_diagonal]

private lemma cj_inv (w : ι → ℂ) (hw : ∀ i, w i ≠ 0) :
    ((hK.eigenvectorUnitary : Matrix ι ι ℂ) * diagonal w * star (hK.eigenvectorUnitary : Matrix ι ι ℂ))⁻¹ =
    (hK.eigenvectorUnitary : Matrix ι ι ℂ) * diagonal (fun i => (w i)⁻¹) *
      star (hK.eigenvectorUnitary : Matrix ι ι ℂ) := by
  apply Matrix.inv_eq_right_inv
  rw [cj_mul K hK]
  have : (fun i => w i * (w i)⁻¹) = fun _ => (1 : ℂ) := funext (fun i => mul_inv_cancel₀ (hw i))
  rw [this, diagonal_one, Matrix.mul_one, Q_mul_star K hK]

private lemma cj_exp (b : ℂ) :
    NormedSpace.exp (b • K) = (hK.eigenvectorUnitary : Matrix ι ι ℂ) *
      diagonal (fun i => Complex.exp (b * (hK.eigenvalues i : ℂ))) *
        star (hK.eigenvectorUnitary : Matrix ι ι ℂ) := by
  set Q := (hK.eigenvectorUnitary : Matrix ι ι ℂ)
  have h1 : b • K = Q * diagonal (fun i => b * (hK.eigenvalues i : ℂ)) * star Q := by
    have := cj_lin K hK 0 b
    simpa using this
  have hinv : Q⁻¹ = star Q := Matrix.inv_eq_right_inv (Q_mul_star K hK)
  have hunit : IsUnit Q := ⟨⟨Q, star Q, Q_mul_star K hK, Q_star_mul K hK⟩, rfl⟩
  rw [h1, ← hinv, Matrix.exp_conj Q _ hunit, Matrix.exp_diagonal]
  have : NormedSpace.exp (fun i => b * (hK.eigenvalues i : ℂ)) =
      fun i => Complex.exp (b * (hK.eigenvalues i : ℂ)) := by
    rw [Pi.exp_def, Complex.exp_eq_exp_ℂ]
  rw [this]

private lemma cj_norm (M : Matrix ι ι ℂ) :
    ‖(hK.eigenvectorUnitary : Matrix ι ι ℂ) * M * star (hK.eigenvectorUnitary : Matrix ι ι ℂ)‖ = ‖M‖ := by
  rw [CStarRing.norm_mul_mem_unitary _ (Unitary.star_mem (Q_mem K hK)),
    CStarRing.norm_mem_unitary_mul _ (Q_mem K hK)]

private lemma eig_le (i : ι) : |hK.eigenvalues i| ≤ ‖K‖ := by
  have h := cj_norm K hK (diagonal (RCLike.ofReal ∘ hK.eigenvalues))
  rw [← spec_eq K hK, Matrix.l2_opNorm_diagonal] at h
  rw [h]
  have := norm_le_pi_norm (RCLike.ofReal ∘ hK.eigenvalues : ι → ℂ) i
  simpa using this

end spectral
section cayleyM
open Matrix

variable {ι : Type} [Fintype ι] [DecidableEq ι] (K : Matrix ι ι ℂ) (hK : K.IsHermitian) (c : ℝ)

private lemma one_add_ne (y : ℝ) : (1 + Complex.I * y : ℂ) ≠ 0 := by
  intro h
  have := congrArg Complex.re h
  simp at this

private lemma cay_diag :
    (1 - (Complex.I * (c : ℂ)) • K) * (1 + (Complex.I * (c : ℂ)) • K)⁻¹ =
      (hK.eigenvectorUnitary : Matrix ι ι ℂ) *
        diagonal (fun i => (1 - Complex.I * ((c * hK.eigenvalues i : ℝ) : ℂ)) *
          (1 + Complex.I * ((c * hK.eigenvalues i : ℝ) : ℂ))⁻¹) *
        star (hK.eigenvectorUnitary : Matrix ι ι ℂ) := by
  have h1 : (1 - (Complex.I * (c : ℂ)) • K) = (1 : ℂ) • (1 : Matrix ι ι ℂ) + (-(Complex.I * (c : ℂ))) • K := by
    rw [one_smul, neg_smul, sub_eq_add_neg]
  have h2 : (1 + (Complex.I * (c : ℂ)) • K) = (1 : ℂ) • (1 : Matrix ι ι ℂ) + (Complex.I * (c : ℂ)) • K := by
    rw [one_smul]
  rw [h1, h2, cj_lin K hK, cj_lin K hK, cj_inv K hK _ (fun i => by
    have := one_add_ne (c * hK.eigenvalues i)
    push_cast at this ⊢
    rwa [← mul_assoc] at this), cj_mul K hK]
  congr 2
  funext i
  push_cast
  ring

include hK in
private lemma cay_norm_le :
    ‖(1 - (Complex.I * (c : ℂ)) • K) * (1 + (Complex.I * (c : ℂ)) • K)⁻¹‖ ≤ 1 := by
  rw [cay_diag K hK c, cj_norm K hK, Matrix.l2_opNorm_diagonal]
  apply pi_norm_le_iff_of_nonneg zero_le_one |>.2
  intro i
  set y := c * hK.eigenvalues i
  rw [norm_mul, norm_inv]
  have e : ‖(1 - Complex.I * (y : ℂ))‖ = ‖(1 + Complex.I * (y : ℂ))‖ := by
    rw [← Complex.norm_conj]
    congr 1
    simp [map_sub, map_add, Complex.conj_ofReal]
  rw [e, mul_inv_cancel₀ (norm_ne_zero_iff.2 (one_add_ne y))]

end cayleyM
section liftS

variable (J a n : ℕ)

private abbrev Zb : Bits a := fun _ => false

private abbrev Rest := {p : Priv J a n // p.2.1 ≠ Zb a}

private def kap : Space J a n ≃ Sum (Sum Unit (Fin J) × Bits n) (Rest J a n) where
  toFun
    | Sum.inl s => Sum.inl (Sum.inl (), s)
    | Sum.inr p => if h : p.2.1 = Zb a then Sum.inl (Sum.inr p.1, p.2.2) else Sum.inr ⟨p, h⟩
  invFun
    | Sum.inl (Sum.inl _, s) => Sum.inl s
    | Sum.inl (Sum.inr t, s) => Sum.inr (t, (Zb a, s))
    | Sum.inr q => Sum.inr q.1
  left_inv := by
    intro x
    rcases x with s | ⟨t, u, s⟩
    · rfl
    · by_cases h : u = Zb a
      · subst h; simp
      · simp [h]
  right_inv := by
    intro y
    rcases y with ⟨u, s⟩ | ⟨⟨t, u, s⟩, h⟩
    · rcases u with u | t
      · rfl
      · simp
    · simp [h]

/-- `M ⊗ I_S` on `pub ⊕ (time ⊗ |0⟩_A)`, identity on the states with nonzero ancilla. -/
private noncomputable def liftS (M : Mat (Sum Unit (Fin J))) : Mat (Space J a n) :=
  Matrix.reindex (kap J a n).symm (kap J a n).symm
    (Matrix.fromBlocks (Matrix.kroneckerMap (· * ·) M (1 : Mat (Bits n))) 0 0 1)

private lemma liftS_apply (M : Mat (Sum Unit (Fin J))) (x y : Space J a n) :
    liftS J a n M x y = Matrix.fromBlocks (Matrix.kroneckerMap (· * ·) M (1 : Mat (Bits n))) 0 0 1
      (kap J a n x) (kap J a n y) := by
  simp [liftS, Matrix.reindex_apply, Matrix.submatrix_apply]

private lemma liftS_mul (M N : Mat (Sum Unit (Fin J))) :
    liftS J a n (M * N) = liftS J a n M * liftS J a n N := by
  unfold liftS
  simp only [Matrix.reindex_apply, Equiv.symm_symm]
  rw [Matrix.submatrix_mul_equiv, Matrix.fromBlocks_multiply]
  have : Matrix.kroneckerMap (· * ·) (M * N) (1 : Mat (Bits n)) =
      Matrix.kroneckerMap (· * ·) M (1 : Mat (Bits n)) *
        Matrix.kroneckerMap (· * ·) N (1 : Mat (Bits n)) := by
    rw [← Matrix.mul_kronecker_mul, Matrix.one_mul]
  rw [this]
  simp

private lemma liftS_one : liftS J a n (1 : Mat (Sum Unit (Fin J))) = 1 := by
  unfold liftS
  have : Matrix.kroneckerMap (· * ·) (1 : Mat (Sum Unit (Fin J))) (1 : Mat (Bits n)) = 1 :=
    Matrix.one_kronecker_one
  rw [this, Matrix.fromBlocks_one]
  simp

private lemma liftS_ct (M : Mat (Sum Unit (Fin J))) :
    liftS J a n M.conjTranspose = (liftS J a n M).conjTranspose := by
  unfold liftS
  simp only [Matrix.reindex_apply, Equiv.symm_symm, Matrix.conjTranspose_submatrix,
    Matrix.fromBlocks_conjTranspose]
  have : Matrix.kroneckerMap (· * ·) M.conjTranspose (1 : Mat (Bits n)) =
      (Matrix.kroneckerMap (· * ·) M (1 : Mat (Bits n))).conjTranspose := by
    rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one]
  rw [this]
  simp

end liftS
section entries

variable (m a n : ℕ)

private lemma kap_inl (s : Bits n) : kap (2 ^ m) a n (Sum.inl s) = Sum.inl (Sum.inl (), s) := rfl

private lemma kap_inr_zero (t : Fin (2 ^ m)) (s : Bits n) :
    kap (2 ^ m) a n (Sum.inr (t, (Zb a, s))) = Sum.inl (Sum.inr t, s) := by
  simp [kap]

private lemma kap_inr_ne (t : Fin (2 ^ m)) (u : Bits a) (s : Bits n) (hu : u ≠ Zb a) :
    kap (2 ^ m) a n (Sum.inr (t, (u, s))) = Sum.inr ⟨(t, (u, s)), hu⟩ := by
  simp [kap, hu]

private lemma ancProj_apply (x y : Bits a × Bits n) :
    ancProj a n x y = if x.1 = Zb a ∧ y.1 = Zb a ∧ x.2 = y.2 then 1 else 0 := by
  unfold ancProj
  rw [Matrix.mul_apply]
  simp only [Matrix.conjTranspose_apply, iota]
  by_cases hx : x.1 = Zb a <;> by_cases hy : y.1 = Zb a
  · simp only [hx, hy, true_and]
    by_cases hxy : x.2 = y.2
    · rw [Finset.sum_eq_single x.2]
      · simp [hxy]
      · intro b _ hb; simp [Ne.symm hb]
      · simp
    · rw [Finset.sum_eq_zero]
      · simp [hxy]
      · intro b _
        by_cases h1 : x.2 = b
        · subst h1
          have : ¬ y.2 = x.2 := fun h => hxy h.symm
          simp [hxy, this]
        · simp [h1]
  · simp [hy]
  · simp [hx]
  · simp [hx]

end entries

section entries3

variable (m a n : ℕ)

private lemma sine_eq (w : ℝ) (hw : 0 ≤ w) : sine w = Real.sqrt (1 - cosine w ^ 2) := by
  unfold sine cosine
  have h1 : (0 : ℝ) < 1 + w / 2 := by linarith
  have : 1 - ((1 - w / 2) / (1 + w / 2)) ^ 2 = (2 * w) / (1 + w / 2) ^ 2 := by
    field_simp
    ring
  rw [this, Real.sqrt_div' _ (by positivity), Real.sqrt_sq h1.le]

private noncomputable def phase (j : Fin (2 ^ m)) : Space (2 ^ m) a n → ℂ :=
  Sum.elim (fun _ => 1) (fun p => if p.1 = j then Complex.I else 1)

private lemma update_eq (w : ℝ) (hw : 0 ≤ w) (j : Fin (2 ^ m)) :
    update (2 ^ m) a n w j =
      liftS (2 ^ m) a n (planeRot (2 ^ m) j (cosine w)) * Matrix.diagonal (phase m a n j) := by
  ext x y
  rw [Matrix.mul_diagonal, liftS_apply]
  rcases x with s | ⟨t, u, s⟩ <;> rcases y with s' | ⟨t', u', s'⟩
  · simp [update, kap_inl, planeRot, Matrix.one_apply, phase]
  · by_cases hu' : u' = Zb a
    · subst hu'
      simp only [update, kap_inl, kap_inr_zero, Matrix.fromBlocks_apply₁₁,
        Matrix.kroneckerMap_apply, planeRot, Matrix.conjTranspose_apply, iota,
        Matrix.one_apply, phase, Sum.elim_inr]
      rw [sine_eq w hw]
      by_cases ht : t' = j <;> by_cases hs : s' = s
      · subst ht; subst hs; simp; ring
      · have : ¬ s = s' := fun h => hs h.symm
        simp [ht, hs, this]
      · simp [ht, hs]
      · have : ¬ s = s' := fun h => hs h.symm
        simp [ht, hs, this]
    · have hu'' : ¬ u' = (fun _ => false) := hu'
      simp [update, kap_inl, kap_inr_ne m a n t' u' s' hu', Matrix.conjTranspose_apply, iota, hu'']
  · by_cases hu : u = Zb a
    · subst hu
      simp only [update, kap_inl, kap_inr_zero, Matrix.fromBlocks_apply₁₁,
        Matrix.kroneckerMap_apply, planeRot, iota, Matrix.one_apply, phase, Sum.elim_inl]
      rw [sine_eq w hw]
      by_cases ht : t = j <;> by_cases hs : s = s'
      · subst ht; subst hs; simp
      · simp [ht, hs]
      · simp [ht, hs]
      · simp [ht, hs]
    · have hu'' : ¬ u = (fun _ => false) := hu
      simp [update, kap_inl, kap_inr_ne m a n t u s hu, iota, hu'']
  · simp only [update, phase, Sum.elim_inr]
    by_cases hu : u = Zb a <;> by_cases hu' : u' = Zb a
    · subst hu; subst hu'
      simp only [kap_inr_zero, Matrix.fromBlocks_apply₁₁, Matrix.kroneckerMap_apply, planeRot,
        Matrix.one_apply]
      by_cases htt : t = t'
      · subst htt
        by_cases ht : t = j
        · subst ht
          by_cases hs : s = s'
          · subst hs
            simp [ancProj_apply, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply]
            ring
          · simp [hs, ancProj_apply, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply]
        · by_cases hs : s = s'
          · subst hs; simp [ht]
          · simp [hs, ht]
      · simp [htt]
    · subst hu
      simp only [kap_inr_zero, kap_inr_ne m a n t' u' s' hu', Matrix.fromBlocks_apply₁₂,
        Matrix.zero_apply, zero_mul]
      have hne : (Zb a, s) ≠ (u', s') := by
        intro h; simp only [Prod.mk.injEq] at h; exact hu' h.1.symm
      by_cases htt : t = t'
      · subst htt
        by_cases ht : t = j
        · subst ht
          simp [ancProj_apply, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, hne,
            Ne.symm hu', hu', Matrix.one_apply]
        · simp [ht, hne, Matrix.one_apply]
      · simp [htt]
    · subst hu'
      simp only [kap_inr_zero, kap_inr_ne m a n t u s hu, Matrix.fromBlocks_apply₂₁,
        Matrix.zero_apply, zero_mul]
      have hne : (u, s) ≠ (Zb a, s') := by
        intro h; simp only [Prod.mk.injEq] at h; exact hu h.1
      by_cases htt : t = t'
      · subst htt
        by_cases ht : t = j
        · subst ht
          simp [ancProj_apply, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, hne,
            hu, Matrix.one_apply]
        · simp [ht, hne, Matrix.one_apply]
      · simp [htt]
    · simp only [kap_inr_ne m a n t u s hu, kap_inr_ne m a n t' u' s' hu',
        Matrix.fromBlocks_apply₂₂, Matrix.one_apply]
      by_cases hp : (t, (u, s)) = (t', (u', s'))
      · simp only [Prod.mk.injEq] at hp
        obtain ⟨h1, h2, h3⟩ := hp
        subst h1; subst h2; subst h3
        by_cases ht : t = j
        · subst ht
          simp [ancProj_apply, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, hu]
        · simp [ht]
      · have hne : (⟨(t, (u, s)), hu⟩ : Rest (2 ^ m) a n) ≠ ⟨(t', (u', s')), hu'⟩ := by
          intro h; apply hp; exact congrArg Subtype.val h
        rw [if_neg hne, zero_mul]
        by_cases htt : t = t'
        · subst htt
          have hne2 : (u, s) ≠ (u', s') := by
            intro h; apply hp; rw [h]
          by_cases ht : t = j
          · subst ht
            simp [ancProj_apply, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, hu, hne2]
          · simp [ht, hne2]
        · simp [htt]

end entries3

section unit7

variable {J : ℕ}

private lemma planeRot_unitary (j : Fin J) (r : ℝ) (hr : r ^ 2 ≤ 1) :
    star (planeRot J j r) * planeRot J j r = 1 := by
  have ht : Real.sqrt (1 - r ^ 2) ^ 2 = 1 - r ^ 2 := Real.sq_sqrt (by linarith)
  have htC : ((Real.sqrt (1 - r ^ 2) : ℝ) : ℂ) ^ 2 = 1 - (r : ℂ) ^ 2 := by exact_mod_cast ht
  ext a b
  rw [Matrix.mul_apply, Fintype.sum_sum_type]
  simp only [Matrix.star_apply, Fintype.univ_unit, Finset.sum_singleton]
  rcases a with u | x <;> rcases b with u' | y
  · simp only [planeRot, Matrix.one_apply_eq]
    rw [Finset.sum_eq_single j]
    · simp only [if_true, Complex.star_def, Complex.conj_ofReal]
      linear_combination htC
    · intro t _ ht'; simp [ht']
    · simp
  · simp only [planeRot, Matrix.one_apply_ne (Sum.inl_ne_inr), Complex.star_def, Complex.conj_ofReal]
    rw [Finset.sum_eq_single j]
    · by_cases hy : y = j
      · subst hy; simp; ring
      · simp [hy, Ne.symm hy]
    · intro t _ ht'; simp [ht']
    · simp
  · simp only [planeRot, Matrix.one_apply_ne (Sum.inr_ne_inl), Complex.star_def, Complex.conj_ofReal]
    rw [Finset.sum_eq_single j]
    · by_cases hx : x = j
      · subst hx; simp; ring
      · simp [hx, Ne.symm hx]
    · intro t _ ht'; simp [ht']
    · simp
  · simp only [planeRot, Complex.star_def]
    by_cases hxy : x = y
    · subst hxy
      rw [Matrix.one_apply_eq]
      rw [Finset.sum_eq_single x]
      · by_cases hx : x = j
        · subst hx; simp only [if_true, map_neg, Complex.conj_ofReal]
          linear_combination htC
        · simp [hx]
      · intro t _ ht'; simp [ht']
      · simp
    · rw [Matrix.one_apply_ne (fun h => hxy (Sum.inr_injective h))]
      rw [Finset.sum_eq_zero]
      · by_cases hx : x = j
        · subst hx; simp [Ne.symm hxy]
        · simp [hx]
      · intro t _
        by_cases h1 : t = x
        · subst h1; simp [hxy]
        · simp [h1]

end unit7

section norms7

private lemma unit_norm_le' {ι : Type} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι ℂ)
    (h : star M * M = 1) : ‖M‖ ≤ 1 := by
  have h1 : ‖M‖ * ‖M‖ = ‖(1 : Matrix ι ι ℂ)‖ := by
    rw [← CStarRing.norm_star_mul_self, h]
  have h2 : ‖(1 : Matrix ι ι ℂ)‖ = ‖(1 : Matrix ι ι ℂ)‖ * ‖(1 : Matrix ι ι ℂ)‖ := by
    have := CStarRing.norm_star_mul_self (x := (1 : Matrix ι ι ℂ))
    rw [star_one, one_mul] at this
    exact this
  have h3 : ‖(1 : Matrix ι ι ℂ)‖ ≤ 1 := by nlinarith [norm_nonneg (1 : Matrix ι ι ℂ)]
  nlinarith [norm_nonneg M]

private lemma one_norm_le {ι : Type} [Fintype ι] [DecidableEq ι] : ‖(1 : Matrix ι ι ℂ)‖ ≤ 1 :=
  unit_norm_le' 1 (by simp)

variable {m a n : ℕ}

private lemma liftS_norm (X : Mat (Sum Unit (Fin (2 ^ m)))) (hX : star X * X = 1) :
    ‖liftS (2 ^ m) a n X‖ ≤ 1 := by
  apply unit_norm_le'
  have : star (liftS (2 ^ m) a n X) = liftS (2 ^ m) a n (star X) := (liftS_ct _ _ _ X).symm
  rw [this, ← liftS_mul, hX, liftS_one]

private lemma update_norm (w : ℝ) (hw : 0 ≤ w) (j : Fin (2 ^ m)) :
    ‖update (2 ^ m) a n w j‖ ≤ 1 := by
  rw [update_eq m a n w hw j]
  have hc : cosine w ^ 2 ≤ 1 := by
    unfold cosine
    have h1 : 0 < 1 + w / 2 := by linarith
    rw [div_pow, div_le_one (by positivity)]
    nlinarith
  calc ‖liftS (2 ^ m) a n (planeRot (2 ^ m) j (cosine w)) * Matrix.diagonal (phase m a n j)‖
      ≤ ‖liftS (2 ^ m) a n (planeRot (2 ^ m) j (cosine w))‖ * ‖Matrix.diagonal (phase m a n j)‖ :=
        norm_mul_le _ _
    _ ≤ 1 * 1 := by
        apply mul_le_mul (liftS_norm _ (planeRot_unitary j _ hc)) _ (norm_nonneg _) zero_le_one
        rw [Matrix.l2_opNorm_diagonal]
        apply pi_norm_le_iff_of_nonneg zero_le_one |>.2
        intro x
        rcases x with s | p
        · simp [phase]
        · simp only [phase, Sum.elim_inr]
          split_ifs <;> simp
    _ = 1 := one_mul 1

private lemma fold_norm_le {ι : Type} [Fintype ι] [DecidableEq ι] (L : List (Matrix ι ι ℂ))
    (hL : ∀ R ∈ L, ‖R‖ ≤ 1) (X : Matrix ι ι ℂ) :
    ‖L.foldl (fun acc R => R * acc) X‖ ≤ ‖X‖ := by
  induction L generalizing X with
  | nil => simp
  | cons R L ih =>
    simp only [List.foldl_cons]
    refine (ih (fun R' hR' => hL R' (List.mem_cons_of_mem _ hR')) _).trans ?_
    calc ‖R * X‖ ≤ ‖R‖ * ‖X‖ := norm_mul_le _ _
      _ ≤ 1 * ‖X‖ := mul_le_mul_of_nonneg_right (hL R List.mem_cons_self) (norm_nonneg _)
      _ = ‖X‖ := one_mul _

private lemma updates_norm (w : ℝ) (hw : 0 ≤ w) : ‖updates (2 ^ m) a n w‖ ≤ 1 := by
  unfold updates
  refine (fold_norm_le _ ?_ 1).trans one_norm_le
  intro R hR
  rw [List.mem_ofFn] at hR
  obtain ⟨j, rfl⟩ := hR
  exact update_norm w hw j

private lemma hamT_star_mul (J : ℕ) (O : Fin J → Mat (Bits a × Bits n))
    (hO : ∀ j, star (O j) * O j = 1) : star (hamT O) * hamT O = 1 := by
  ext x y
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  simp only [Matrix.star_apply, hamT]
  rw [Finset.sum_eq_single x.1]
  · simp only [if_true]
    by_cases hxy : x.1 = y.1
    · simp only [hxy, if_true]
      have h1 : (∑ k, star (O y.1 k x.2) * O y.1 k y.2) = (1 : Mat (Bits a × Bits n)) x.2 y.2 := by
        rw [← hO y.1, Matrix.mul_apply]; rfl
      rw [h1]
      by_cases h2 : x.2 = y.2
      · have : x = y := Prod.ext hxy h2
        subst this
        rw [Matrix.one_apply_eq, Matrix.one_apply_eq]
      · have : x ≠ y := fun h => h2 (congrArg Prod.snd h)
        rw [Matrix.one_apply_ne h2, Matrix.one_apply_ne this]
    · simp only [hxy, if_false, mul_zero, Finset.sum_const_zero]
      rw [Matrix.one_apply_ne (fun h => hxy (congrArg Prod.fst h))]
  · intro b _ hb
    apply Finset.sum_eq_zero
    intro k _
    simp [hb]
  · simp

private lemma querySum_norm (J : ℕ) (O : Fin J → Mat (Bits a × Bits n))
    (hO : ∀ j, star (O j) * O j = 1) : ‖querySum O‖ ≤ 1 := by
  apply unit_norm_le'
  show (querySum O).conjTranspose * querySum O = 1
  unfold querySum
  rw [Matrix.fromBlocks_conjTranspose, Matrix.fromBlocks_multiply]
  have h := hamT_star_mul J O hO
  rw [show star (hamT O) = (hamT O).conjTranspose from rfl] at h
  rw [h]
  simp [Matrix.fromBlocks_one]

/-- Blocks of a matrix on `ι ⊕ κ` are no larger than the matrix. -/
private lemma blk12_norm {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (S : Matrix (Sum ι κ) (Sum ι κ) ℂ) :
    ‖(Matrix.of fun x y => S (Sum.inl x) (Sum.inr y) : Matrix ι κ ℂ)‖ ≤ ‖S‖ ∧
      ‖(Matrix.of fun x y => S (Sum.inr x) (Sum.inr y) : Matrix κ κ ℂ)‖ ≤ ‖S‖ := by
  let E1 : Matrix (Sum ι κ) ι ℂ := Matrix.of fun z x => if z = Sum.inl x then 1 else 0
  let E2 : Matrix (Sum ι κ) κ ℂ := Matrix.of fun z x => if z = Sum.inr x then 1 else 0
  have hE1 : E1.conjTranspose * E1 = 1 := by
    ext x y
    rw [Matrix.mul_apply, Fintype.sum_sum_type]
    simp only [E1, Matrix.conjTranspose_apply, Matrix.of_apply]
    by_cases hxy : x = y
    · subst hxy; simp
    · simp [Matrix.one_apply_ne hxy, hxy, Ne.symm hxy]
  have hE2 : E2.conjTranspose * E2 = 1 := by
    ext x y
    rw [Matrix.mul_apply, Fintype.sum_sum_type]
    simp only [E2, Matrix.conjTranspose_apply, Matrix.of_apply]
    by_cases hxy : x = y
    · subst hxy; simp
    · simp [Matrix.one_apply_ne hxy, hxy, Ne.symm hxy]
  have nE : ∀ {τ : Type} [Fintype τ] [DecidableEq τ] (E : Matrix (Sum ι κ) τ ℂ),
      E.conjTranspose * E = 1 → ‖E‖ ≤ 1 := by
    intro τ _ _ E hE
    have h := Matrix.l2_opNorm_conjTranspose_mul_self E
    rw [hE] at h
    have h3 : ‖(1 : Matrix τ τ ℂ)‖ ≤ 1 := one_norm_le
    nlinarith [norm_nonneg E]
  have e12 : (Matrix.of fun x y => S (Sum.inl x) (Sum.inr y) : Matrix ι κ ℂ) = E1.conjTranspose * S * E2 := by
    ext x y
    rw [Matrix.mul_apply, Fintype.sum_sum_type]
    simp only [Matrix.mul_apply, Fintype.sum_sum_type, E1, E2, Matrix.conjTranspose_apply,
      Matrix.of_apply]
    simp
  have e22 : (Matrix.of fun x y => S (Sum.inr x) (Sum.inr y) : Matrix κ κ ℂ) = E2.conjTranspose * S * E2 := by
    ext x y
    rw [Matrix.mul_apply, Fintype.sum_sum_type]
    simp only [Matrix.mul_apply, Fintype.sum_sum_type, E1, E2, Matrix.conjTranspose_apply,
      Matrix.of_apply]
    simp
  have b1 := nE E1 hE1
  have b2 := nE E2 hE2
  constructor
  · rw [e12]
    calc ‖E1.conjTranspose * S * E2‖ ≤ ‖E1.conjTranspose * S‖ * ‖E2‖ := Matrix.l2_opNorm_mul _ _
      _ ≤ (‖E1.conjTranspose‖ * ‖S‖) * ‖E2‖ := by gcongr; exact Matrix.l2_opNorm_mul _ _
      _ ≤ (1 * ‖S‖) * 1 := by
          rw [Matrix.l2_opNorm_conjTranspose]
          gcongr
      _ = ‖S‖ := by ring
  · rw [e22]
    calc ‖E2.conjTranspose * S * E2‖ ≤ ‖E2.conjTranspose * S‖ * ‖E2‖ := Matrix.l2_opNorm_mul _ _
      _ ≤ (‖E2.conjTranspose‖ * ‖S‖) * ‖E2‖ := by gcongr; exact Matrix.l2_opNorm_mul _ _
      _ ≤ (1 * ‖S‖) * 1 := by
          rw [Matrix.l2_opNorm_conjTranspose]
          gcongr
      _ = ‖S‖ := by ring

private lemma G_norm {ι : Type} [Fintype ι] [DecidableEq ι] (N : ℕ) (hN : 1 ≤ N) (A : Matrix ι ι ℂ)
    (hA : ‖A‖ ≤ 1) : ‖G N A‖ ≤ 1 := by
  have hpow : ∀ k : ℕ, ‖A ^ k‖ ≤ 1 := by
    intro k
    induction k with
    | zero => rw [pow_zero]; exact one_norm_le
    | succ k ih =>
      rw [pow_succ']
      calc ‖A * A ^ k‖ ≤ ‖A‖ * ‖A ^ k‖ := norm_mul_le _ _
        _ ≤ 1 * 1 := mul_le_mul hA ih (norm_nonneg _) zero_le_one
        _ = 1 := one_mul 1
  unfold G
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  rw [norm_smul, norm_inv, Complex.norm_natCast]
  calc (N : ℝ)⁻¹ * ‖∑ k ∈ Finset.range N, A ^ k‖ ≤ (N : ℝ)⁻¹ * ∑ k ∈ Finset.range N, ‖A ^ k‖ :=
        mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
    _ ≤ (N : ℝ)⁻¹ * ∑ k ∈ Finset.range N, (1 : ℝ) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun k _ => hpow k)) (by positivity)
    _ = 1 := by simp; field_simp

end norms7

section gammaB

variable {a n : ℕ}

private lemma midpoint_norm (α w : ℝ) (K : Mat (Bits n)) (hK : K.IsHermitian) :
    ‖TDHamSim.QueryOptimal.midpoint α w K‖ ≤ 1 := by
  unfold TDHamSim.QueryOptimal.midpoint
  have h2 : (1 + (Complex.I * ((w / (2 * α) : ℝ) : ℂ)) • K) =
      (1 : ℂ) • (1 : Mat (Bits n)) + (Complex.I * ((w / (2 * α) : ℝ) : ℂ)) • K := by rw [one_smul]
  rw [h2, cj_lin K hK, cj_inv K hK _ (fun i => by
    have := one_add_ne ((w / (2 * α)) * hK.eigenvalues i)
    push_cast at this ⊢
    rwa [← mul_assoc] at this), cj_norm K hK, Matrix.l2_opNorm_diagonal]
  apply pi_norm_le_iff_of_nonneg zero_le_one |>.2
  intro i
  rw [norm_inv]
  apply inv_le_one_of_one_le₀
  set y := (w / (2 * α)) * hK.eigenvalues i
  have : (1 : ℂ) + Complex.I * ((w / (2 * α) : ℝ) : ℂ) * (hK.eigenvalues i : ℂ) = 1 + Complex.I * (y : ℂ) := by
    simp only [y]; push_cast; ring
  rw [this]
  have h3 := Complex.abs_re_le_norm ((1 : ℂ) + Complex.I * (y : ℂ))
  have h4 : ((1 : ℂ) + Complex.I * (y : ℂ)).re = 1 := by simp
  rw [h4, abs_one] at h3
  exact h3

end gammaB

section gammaC

variable {a n : ℕ}

private lemma iota_ct_iota' : (iota a n).conjTranspose * iota a n = 1 := by
  ext s s'
  rw [Matrix.mul_apply]
  simp only [Matrix.conjTranspose_apply, iota]
  by_cases hss : s = s'
  · subst hss
    rw [Finset.sum_eq_single ((fun _ => false), s)]
    · simp
    · intro b _ hb
      by_cases h : b.1 = (fun _ => false) ∧ b.2 = s
      · exact absurd (Prod.ext h.1 h.2) hb
      · simp [h]
    · simp
  · rw [Finset.sum_eq_zero]
    · simp [hss]
    · intro b _
      by_cases h1 : b.1 = (fun _ => false) ∧ b.2 = s
      · have : ¬ (b.1 = (fun _ => false) ∧ b.2 = s') := by
          intro h2; exact hss (h1.2.symm.trans h2.2)
        simp [h1, this, hss]
      · simp [h1]

private lemma catalyst_sq (α w : ℝ) (hw : 0 ≤ w) (K : Mat (Bits n)) (hK : K.IsHermitian)
    (O : Mat (Bits a × Bits n)) (hO : O.IsHermitian) (hOO : O * O = 1) :
    ‖catalyst α w K O‖ ^ 2 ≤ w := by
  set M := TDHamSim.QueryOptimal.midpoint α w K with hM
  have hMn : ‖M‖ ≤ 1 := midpoint_norm α w K hK
  have hOh : O.conjTranspose = O := hO
  have hct : (catalyst α w K O).conjTranspose * catalyst α w K O =
      (w : ℂ) • (M.conjTranspose * M) := by
    unfold catalyst
    rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_add, Matrix.conjTranspose_one, Matrix.conjTranspose_smul, hOh]
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    have h1 : (1 + star Complex.I • O) * (1 + Complex.I • O) = (2 : ℂ) • (1 : Mat (Bits a × Bits n)) := by
      rw [Complex.star_def, Complex.conj_I, add_mul, mul_add, mul_add, Matrix.one_mul, Matrix.mul_one,
        Matrix.one_mul, Matrix.smul_mul, Matrix.mul_smul]
      rw [hOO, smul_smul, show -Complex.I * Complex.I = 1 by rw [neg_mul, Complex.I_mul_I, neg_neg],
        one_smul, two_smul, neg_smul]
      abel
    have h2 : M.conjTranspose * ((iota a n).conjTranspose * (1 + star Complex.I • O)) *
        ((1 + Complex.I • O) * iota a n * M) = (2 : ℂ) • (M.conjTranspose * M) := by
      calc M.conjTranspose * ((iota a n).conjTranspose * (1 + star Complex.I • O)) *
            ((1 + Complex.I • O) * iota a n * M)
          = M.conjTranspose * ((iota a n).conjTranspose * ((1 + star Complex.I • O) *
              (1 + Complex.I • O)) * iota a n) * M := by simp only [Matrix.mul_assoc]
        _ = (2 : ℂ) • (M.conjTranspose * M) := by
            rw [h1, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, iota_ct_iota', Matrix.mul_smul,
              Matrix.mul_one, Matrix.smul_mul]
    rw [h2, smul_smul]
    congr 1
    have hs : (star ((Real.sqrt (w / 2) : ℝ) : ℂ)) * ((Real.sqrt (w / 2) : ℝ) : ℂ) * 2 = (w : ℂ) := by
      rw [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul, Real.mul_self_sqrt (by linarith)]
      push_cast; ring
    exact hs
  have h := Matrix.l2_opNorm_conjTranspose_mul_self (catalyst α w K O)
  rw [hct, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hw,
    Matrix.l2_opNorm_conjTranspose_mul_self] at h
  rw [pow_two, ← h]
  have : ‖M‖ * ‖M‖ ≤ 1 := by nlinarith [norm_nonneg M]
  nlinarith

private lemma prefix_norm (H : ℝ → Mat (Bits n)) (α T : ℝ) (J k : ℕ)
    (hK : ∀ j < k, (H (grid J T j)).IsHermitian) : ‖cayleyPrefix H α T J k‖ ≤ 1 := by
  unfold cayleyPrefix
  refine (fold_norm_le _ ?_ 1).trans one_norm_le
  intro R hR
  rw [List.mem_map] at hR
  obtain ⟨j, hj, rfl⟩ := hR
  rw [List.mem_range] at hj
  unfold cayley
  exact cay_norm_le _ (hK j hj) _

end gammaC

section gammaD

variable {a n : ℕ}

private lemma grid_mem (J : ℕ) (hJ : 0 < J) (T : ℝ) (hT : 0 < T) (k : ℕ) (hk : k ≤ J) :
    grid J T k ∈ Set.Icc 0 T := by
  have hJr : (0 : ℝ) < J := by exact_mod_cast hJ
  unfold grid
  constructor
  · positivity
  · rw [div_le_iff₀ hJr]
    have : (k : ℝ) ≤ J := by exact_mod_cast hk
    nlinarith

private lemma gamma_norm (J : ℕ) (hJ : 0 < J) (H : ℝ → Mat (Bits n)) (α β T : ℝ) (hα : 0 < α)
    (hT : 0 < T) (hH : IsHamiltonian H α β T) (O : Fin J → Mat (Bits a × Bits n))
    (hO : IsHAMT H α T O) :
    ‖gamma H α T O‖ ≤ Real.sqrt (α * T) := by
  have hJr : (0 : ℝ) < J := by exact_mod_cast hJ
  set w := stepWeight α T J with hw
  have hw0 : 0 ≤ w := by rw [hw]; unfold stepWeight; positivity
  set Γj : Fin J → Matrix (Bits a × Bits n) (Bits n) ℂ := fun j =>
    catalyst α w (H (grid J T j)) (O j) * cayleyPrefix H α T J j with hΓj
  have hsum : (gamma H α T O).conjTranspose * gamma H α T O = ∑ j, (Γj j).conjTranspose * Γj j := by
    ext y y'
    rw [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.sum_apply]
    apply Finset.sum_congr rfl
    intro j _
    rw [Matrix.mul_apply]
    rfl
  have hHerm : ∀ k ≤ J, (H (grid J T k)).IsHermitian := fun k hk =>
    (hH.1 _ (grid_mem J hJ T hT k hk)).1
  have hbound : ∀ j : Fin J, ‖Γj j‖ ^ 2 ≤ w := by
    intro j
    have hOj := hO j
    have hOO : O j * O j = 1 := by
      have h1 := hOj.2.1.1
      have h2 : (O j).conjTranspose = O j := hOj.1
      rw [h2] at h1
      exact h1
    have hc := catalyst_sq α w hw0 (H (grid J T j)) (hHerm j j.isLt.le) (O j) hOj.1 hOO
    have hp := prefix_norm H α T J j (fun k hk => hHerm k (by omega))
    simp only [hΓj]
    have h1 : ‖catalyst α w (H (grid J T j)) (O j) * cayleyPrefix H α T J j‖ ≤
        ‖catalyst α w (H (grid J T j)) (O j)‖ := by
      calc ‖catalyst α w (H (grid J T j)) (O j) * cayleyPrefix H α T J j‖
          ≤ ‖catalyst α w (H (grid J T j)) (O j)‖ * ‖cayleyPrefix H α T J j‖ := Matrix.l2_opNorm_mul _ _
        _ ≤ ‖catalyst α w (H (grid J T j)) (O j)‖ * 1 := by gcongr
        _ = _ := mul_one _
    have h0 : 0 ≤ ‖catalyst α w (H (grid J T j)) (O j) * cayleyPrefix H α T J j‖ := norm_nonneg _
    nlinarith
  have hsq : ‖gamma H α T O‖ ^ 2 ≤ α * T := by
    rw [pow_two, ← Matrix.l2_opNorm_conjTranspose_mul_self, hsum]
    calc ‖∑ j, (Γj j).conjTranspose * Γj j‖ ≤ ∑ j, ‖(Γj j).conjTranspose * Γj j‖ := norm_sum_le _ _
      _ = ∑ j, ‖Γj j‖ ^ 2 := by
          apply Finset.sum_congr rfl; intro j _
          rw [Matrix.l2_opNorm_conjTranspose_mul_self, pow_two]
      _ ≤ ∑ _j : Fin J, w := Finset.sum_le_sum (fun j _ => hbound j)
      _ = α * T := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hw]
          unfold stepWeight
          field_simp
  exact Real.le_sqrt_of_sq_le hsq

end gammaD

section poly

variable {ι : Type} [Fintype ι] [DecidableEq ι] (q : ℕ) (hq : 1 ≤ q) (A : Matrix ι ι ℂ)

private noncomputable def Wc : Matrix ι ι ℂ :=
  ∑ j ∈ Finset.range (q + 1), ∑ l ∈ Finset.range (2 * q),
    (((2 * q : ℕ) : ℂ)⁻¹ * ((bCoeff q j : ℝ) : ℂ)) • A ^ (2 * j + l)

private lemma e_top : eCoeff q (4 * q) = 0 := by
  unfold eCoeff
  rw [Finset.sum_eq_zero, mul_zero]
  intro j hj
  rw [Finset.mem_range] at hj
  rw [if_neg (by omega)]

private lemma abel_sum (L : ℕ) :
    ∑ r ∈ Finset.range L, (((eCoeff q r - eCoeff q (r + 1) : ℝ) : ℂ)) • ∑ k ∈ Finset.range (r + 1), A ^ k =
      ∑ k ∈ Finset.range L, (((eCoeff q k - eCoeff q L : ℝ) : ℂ)) • A ^ k := by
  induction L with
  | zero => simp
  | succ L ih =>
    rw [Finset.sum_range_succ, ih, Finset.sum_range_succ (fun k => (((eCoeff q k - eCoeff q (L + 1) : ℝ) : ℂ)) • A ^ k)]
    rw [Finset.smul_sum, Finset.sum_range_succ (fun k => (((eCoeff q L - eCoeff q (L + 1) : ℝ) : ℂ)) • A ^ k)]
    rw [← add_assoc, ← Finset.sum_add_distrib]
    congr 1
    apply Finset.sum_congr rfl
    intro k _
    rw [← add_smul]
    congr 1
    push_cast; ring

include hq in
private lemma lhs_eq :
    ∑ r ∈ Finset.range (4 * q), ((lambda q (r + 1) : ℝ) : ℂ) • G (r + 1) A = Wc q A := by
  have e1 : ∀ r ∈ Finset.range (4 * q), ((lambda q (r + 1) : ℝ) : ℂ) • G (r + 1) A =
      (((eCoeff q r - eCoeff q (r + 1) : ℝ) : ℂ)) • ∑ k ∈ Finset.range (r + 1), A ^ k := by
    intro r _
    unfold G lambda
    rw [smul_smul]
    congr 1
    have hr : ((r + 1 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero r
    simp only [Nat.add_sub_cancel]
    push_cast
    field_simp
  rw [Finset.sum_congr rfl e1, abel_sum, e_top]
  simp only [sub_zero]
  -- expand `eCoeff`
  unfold Wc eCoeff
  have e2 : ∀ k ∈ Finset.range (4 * q),
      (((2 * q : ℝ)⁻¹ * ∑ j ∈ Finset.range (q + 1),
        (if 2 * j ≤ k ∧ k - 2 * j < 2 * q then bCoeff q j else 0) : ℝ) : ℂ) • A ^ k =
      ∑ j ∈ Finset.range (q + 1), if 2 * j ≤ k ∧ k - 2 * j < 2 * q then
        (((2 * q : ℕ) : ℂ)⁻¹ * ((bCoeff q j : ℝ) : ℂ)) • A ^ k else 0 := by
    intro k _
    rw [Complex.ofReal_mul, Complex.ofReal_sum, Finset.mul_sum, Finset.sum_smul]
    apply Finset.sum_congr rfl
    intro j _
    split_ifs <;> push_cast <;> simp
  rw [Finset.sum_congr rfl e2, Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j hj
  rw [Finset.mem_range] at hj
  rw [← Finset.sum_filter]
  have hset : (Finset.range (4 * q)).filter (fun k => 2 * j ≤ k ∧ k - 2 * j < 2 * q) =
      Finset.Ico (2 * j) (2 * j + 2 * q) := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
    constructor
    · rintro ⟨_, h1, h2⟩; exact ⟨h1, by omega⟩
    · rintro ⟨h1, h2⟩; exact ⟨by omega, h1, by omega⟩
  rw [hset, Finset.sum_Ico_eq_sum_range]
  simp only [Nat.add_sub_cancel_left]

private lemma rhs_eq :
    Q A ^ q * G (2 * q) A = Wc q A := by
  unfold Q G Wc
  rw [smul_pow, add_comm (1 : Matrix ι ι ℂ), (Commute.one_right (A ^ 2)).add_pow]
  rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Finset.sum_mul, Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [one_pow, Matrix.mul_one, Finset.mul_sum, Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro l _
  rw [← Nat.cast_comm, Matrix.mul_assoc]
  rw [show ((q.choose j : ℕ) : Matrix ι ι ℂ) * ((A ^ 2) ^ j * A ^ l) =
      ((q.choose j : ℕ) : ℂ) • A ^ (2 * j + l) by
    rw [Nat.cast_smul_eq_nsmul ℂ, nsmul_eq_mul, ← pow_mul, ← pow_add]]
  rw [smul_smul]
  congr 1
  unfold bCoeff
  push_cast
  rw [zpow_neg, zpow_natCast]
  simp only [one_div, inv_pow]
  ring

end poly

/-- Proposition 7 (Combination of reuse lengths), arXiv:2608.06094v1, p. 22: for an integer
`q ≥ max{1, αT}` and `J = 2^m ≥ q` (i.e. `w ≤ αT/q`), the coefficients `λ_N` of (48)–(50) satisfy
`Σ_{N=1}^{4q} λ_N = 1`, `Λ = Σ_N |λ_N| = 2 − 2^{1−q} < 2`, and `Ũ = Σ_{N=1}^{4q} λ_N P_N` built from
the reuse operators of Section 5 obeys `‖U^C − Ũ‖ ≤ √(αT) (12eαT/q)^q`. -/
theorem solution {n a : ℕ} (m q : ℕ) (H : ℝ → Mat (Bits n))
    (O : Fin (2 ^ m) → Mat (Bits a × Bits n)) (α β T : ℝ)
    (hα : 0 < α) (hβ : 0 ≤ β) (hT : 0 < T) (hH : IsHamiltonian H α β T)
    (hO : IsHAMT H α T O) (hq : 1 ≤ q) (hαT : α * T ≤ q) (hJ : q ≤ 2 ^ m)
    (Fs : (N : ℕ) → Matrix (Fin N) (Fin N) ℂ) (hFs : ∀ r : ℕ, IsUniformPrep (Fs (r + 1))) :
    (∑ r ∈ Finset.range (4 * q), lambda q (r + 1)) = 1 ∧
      normalization q = 2 - (2 : ℝ) ^ (1 - (q : ℤ)) ∧ normalization q < 2 ∧
      opNorm (cayleyProduct H α T (2 ^ m) - cayleyUTilde q (stepWeight α T (2 ^ m)) O Fs) ≤
        Real.sqrt (α * T) * (12 * Real.exp 1 * α * T / q) ^ q := by
  refine ⟨part_sum q hq, part_norm q hq, ?_, ?_⟩
  · rw [part_norm q hq]
    have : (0 : ℝ) < (2 : ℝ) ^ (1 - (q : ℤ)) := zpow_pos (by norm_num) _
    linarith
  -- the analytic bound
  have hJpos : (0 : ℝ) < ((2 ^ m : ℕ) : ℝ) := by positivity
  have hqJ : (q : ℝ) ≤ ((2 ^ m : ℕ) : ℝ) := by exact_mod_cast hJ
  have hw0 : 0 ≤ stepWeight α T (2 ^ m) := by unfold stepWeight; positivity
  have hw1 : stepWeight α T (2 ^ m) ≤ 1 := by
    unfold stepWeight
    rw [div_le_one hJpos]
    linarith
  set w := stepWeight α T (2 ^ m) with hwdef
  set C := crossBlock w O with hCdef
  set A := privateBlock w O with hAdef
  set Γ := gamma H α T O with hΓdef
  have hdiff : cayleyProduct H α T (2 ^ m) - cayleyUTilde q w O Fs =
      C * (Q A ^ q * G (2 * q) A) * Γ := by
    have hsum := part_sum q hq
    unfold cayleyUTilde
    have e1 : cayleyProduct H α T (2 ^ m) =
        ∑ r ∈ Finset.range (4 * q), ((lambda q (r + 1) : ℝ) : ℂ) • cayleyProduct H α T (2 ^ m) := by
      rw [← Finset.sum_smul, ← Complex.ofReal_sum, hsum, Complex.ofReal_one, one_smul]
    rw [e1, ← Finset.sum_sub_distrib]
    have e2 : ∀ r ∈ Finset.range (4 * q),
        ((lambda q (r + 1) : ℝ) : ℂ) • cayleyProduct H α T (2 ^ m) -
          ((lambda q (r + 1) : ℝ) : ℂ) • cayleyReuseP (r + 1) w O (Fs (r + 1)) =
        C * (((lambda q (r + 1) : ℝ) : ℂ) • G (r + 1) A) * Γ := by
      intro r _
      rw [← smul_sub, TDHamSim.OptimalQuery.lemma_4 m (r + 1) H O α β T hα hβ hT hw1 hH hO
        (Fs (r + 1)) (hFs r)]
      rw [Matrix.mul_smul, Matrix.smul_mul]
    rw [Finset.sum_congr rfl e2, ← Matrix.sum_mul, ← Matrix.mul_sum, lhs_eq q hq A, ← rhs_eq q A]
  have hO1 : ∀ j, star (O j) * O j = 1 := fun j => (hO j).2.1.1
  have hS : ‖transducer w O‖ ≤ 1 := by
    unfold transducer
    calc ‖updates (2 ^ m) a n w * querySum O‖ ≤ ‖updates (2 ^ m) a n w‖ * ‖querySum O‖ :=
          norm_mul_le _ _
      _ ≤ 1 * 1 := mul_le_mul (updates_norm w hw0) (querySum_norm _ O hO1) (norm_nonneg _)
          zero_le_one
      _ = 1 := one_mul 1
  have hblk := blk12_norm (transducer w O)
  have hC : ‖C‖ ≤ 1 := hblk.1.trans hS
  have hA : ‖A‖ ≤ 1 := hblk.2.trans hS
  have hQ := TDHamSim.QueryOptimal.proposition_7 m q H O α β T hα hβ hT hH hO hq hαT hJ
  have hG := G_norm (2 * q) (by omega) A hA
  have hΓ := gamma_norm (2 ^ m) (by positivity) H α β T hα hT hH O hO
  unfold opNorm at hQ ⊢
  rw [hdiff]
  have hQ0 : 0 ≤ (12 * Real.exp 1 * α * T / q) ^ q := by
    have : 0 ≤ 12 * Real.exp 1 * α * T / q := by positivity
    positivity
  calc ‖C * (Q A ^ q * G (2 * q) A) * Γ‖ ≤ ‖C * (Q A ^ q * G (2 * q) A)‖ * ‖Γ‖ :=
        Matrix.l2_opNorm_mul _ _
    _ ≤ (‖C‖ * (‖Q A ^ q‖ * ‖G (2 * q) A‖)) * ‖Γ‖ := by
        gcongr
        refine (Matrix.l2_opNorm_mul _ _).trans ?_
        gcongr
        exact norm_mul_le _ _
    _ ≤ (1 * ((12 * Real.exp 1 * α * T / q) ^ q * 1)) * Real.sqrt (α * T) := by
        gcongr
    _ = Real.sqrt (α * T) * (12 * Real.exp 1 * α * T / q) ^ q := by ring
