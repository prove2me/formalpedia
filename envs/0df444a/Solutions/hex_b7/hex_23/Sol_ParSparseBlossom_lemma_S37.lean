-- Prove2me | solution 1 for ParSparseBlossom.lemma_S37
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T18:58:19.791329+00:00
-- url     : https://prove2.me/submissions/86e6e58d-d2c0-41d6-9add-b32836f19eb8

import Mathlib
import Definitions.hex_c7.hex_a1.Def_ParSparseBlossom_Parameters

set_option autoImplicit false

open scoped ENNReal NNReal
open Filter

open ParSparseBlossom

namespace PSBS37

lemma target_ge (φmin q : ℝ) (hφ1 : φmin < 1) (hq0 : 0 < q) (k : ℕ) :
    φmin ≤ phiTarget φmin q k := by
  unfold phiTarget
  have : 0 ≤ (1 - φmin) * q ^ (k - 1) := mul_nonneg (by linarith) (pow_nonneg hq0.le _)
  linarith

/-- `φ̄_{j+1} - φ̄_{j+2} = (1 - φ_min)(1 - q) q^j`. -/
lemma target_diff (φmin q : ℝ) (j : ℕ) :
    phiTarget φmin q (j + 1) - phiTarget φmin q (j + 1 + 1) = (1 - φmin) * (1 - q) * q ^ j := by
  unfold phiTarget
  simp only [Nat.add_sub_cancel]
  rw [pow_succ]
  ring

/-- The explicit admissible buffer. -/
noncomputable def bExp (φmin q : ℝ) (k : ℕ) (d φ : ℝ) : ℕ :=
  ⌈max d (max (2 * d / φ) ((φ + 2) * d / ((φ - phiTarget φmin q (k + 1)) * φ)))⌉₊ + 1

lemma adm_explicit (φmin q : ℝ) (hφ0 : 0 < φmin) (hφ1 : φmin < 1) (hq0 : 0 < q) (hq1 : q < 1)
    (j : ℕ) (d φ : ℝ) (hd : 0 < d) (hφ : phiTarget φmin q (j + 1) ≤ φ) :
    SchedAdmissible φmin q (j + 1) d φ (bExp φmin q (j + 1) d φ) := by
  have hφpos : 0 < φ := lt_of_lt_of_le hφ0 ((target_ge φmin q hφ1 hq0 _).trans hφ)
  set g := φ - phiTarget φmin q (j + 1 + 1) with hg
  have hgpos : 0 < g := by
    have h1 := target_diff φmin q j
    have h2 : 0 < (1 - φmin) * (1 - q) * q ^ j :=
      mul_pos (mul_pos (by linarith) (by linarith)) (pow_pos hq0 _)
    rw [hg]; linarith
  set B : ℝ := max d (max (2 * d / φ) ((φ + 2) * d / (g * φ))) with hB
  have hbB : B < ((bExp φmin q (j + 1) d φ : ℕ) : ℝ) := by
    unfold bExp
    rw [← hg, ← hB]
    push_cast
    have := Nat.le_ceil B
    linarith
  set b : ℝ := ((bExp φmin q (j + 1) d φ : ℕ) : ℝ) with hbdef
  have hb1 : d < b := lt_of_le_of_lt (le_max_left _ _) hbB
  have hb2 : 2 * d / φ < b :=
    lt_of_le_of_lt ((le_max_left _ _).trans (le_max_right _ _)) hbB
  have hb3 : (φ + 2) * d / (g * φ) < b :=
    lt_of_le_of_lt ((le_max_right _ _).trans (le_max_right _ _)) hbB
  have hbpos : 0 < b := lt_trans hd hb1
  refine ⟨hb1.le, ?_, ?_⟩
  · rw [div_lt_iff₀ hbpos]
    rw [div_lt_iff₀ hφpos] at hb2
    linarith
  · unfold PhiNext
    have hden : 0 < (φ + 1) * d + φ * b := by positivity
    have key : (φ + 2) * d / ((φ + 1) * d + φ * b) ≤ g := by
      rw [div_le_iff₀ hden]
      rw [div_lt_iff₀ (by positivity)] at hb3
      have hpos3 : 0 < g * (φ + 1) * d := mul_pos (mul_pos hgpos (by linarith)) hd
      nlinarith [hb3, hpos3]
    linarith

lemma schedB_spec (φmin q : ℝ) (k : ℕ) (d φ : ℝ)
    (h : ∃ b : ℕ, 0 < b ∧ SchedAdmissible φmin q k d φ b) :
    0 < schedB φmin q k d φ ∧ SchedAdmissible φmin q k d φ (schedB φmin q k d φ) := by
  classical
  unfold schedB
  rw [dif_pos h]
  exact Nat.find_spec h

lemma schedB_le (φmin q : ℝ) (k : ℕ) (d φ : ℝ) (n : ℕ) (hn : 0 < n)
    (h : SchedAdmissible φmin q k d φ n) : schedB φmin q k d φ ≤ n := by
  classical
  have hex : ∃ b : ℕ, 0 < b ∧ SchedAdmissible φmin q k d φ b := ⟨n, hn, h⟩
  unfold schedB
  rw [dif_pos hex]
  exact Nat.find_min' hex ⟨hn, h⟩

lemma state_succ (φmin q wmax : ℝ) (k : ℕ) :
    schedD φmin q wmax (k + 2) = 3 * schedD φmin q wmax (k + 1) +
        4 * (schedB φmin q (k + 1) (schedD φmin q wmax (k + 1)) (schedPhi φmin q wmax (k + 1)) : ℝ) +
        2 * wmax ∧
      schedPhi φmin q wmax (k + 2) = PhiNext (schedD φmin q wmax (k + 1))
        (schedPhi φmin q wmax (k + 1))
        (schedB φmin q (k + 1) (schedD φmin q wmax (k + 1)) (schedPhi φmin q wmax (k + 1))) := by
  constructor <;> rfl

lemma phiNext_le (d φ b : ℝ) (hd : 0 < d) (hφ : 0 < φ) (hb : 0 ≤ b) : PhiNext d φ b ≤ φ := by
  unfold PhiNext
  have : 0 ≤ (φ + 2) * d / ((φ + 1) * d + φ * b) := by positivity
  linarith

lemma invariant (φmin q wmax : ℝ) (hφ0 : 0 < φmin) (hφ1 : φmin < 1) (hq0 : 0 < q)
    (hq1 : q < 1) (hw : 0 < wmax) :
    ∀ j : ℕ, 1 ≤ schedD φmin q wmax (j + 1) ∧
      phiTarget φmin q (j + 1) ≤ schedPhi φmin q wmax (j + 1) ∧
      schedPhi φmin q wmax (j + 1) ≤ 1 := by
  intro j
  induction j with
  | zero =>
    refine ⟨?_, ?_, ?_⟩
    · show 1 ≤ wmax + 1; linarith
    · show phiTarget φmin q 1 ≤ 1
      unfold phiTarget; simp
    · show (1 : ℝ) ≤ 1; exact le_refl _
  | succ j ih =>
    obtain ⟨hd, hφ, hφ1'⟩ := ih
    have hd0 : 0 < schedD φmin q wmax (j + 1) := by linarith
    have hex : ∃ b : ℕ, 0 < b ∧ SchedAdmissible φmin q (j + 1) (schedD φmin q wmax (j + 1))
        (schedPhi φmin q wmax (j + 1)) b :=
      ⟨_, Nat.succ_pos _, adm_explicit φmin q hφ0 hφ1 hq0 hq1 j _ _ hd0 hφ⟩
    obtain ⟨_, hadm⟩ := schedB_spec φmin q (j + 1) _ _ hex
    obtain ⟨hD, hP⟩ := state_succ φmin q wmax j
    have hφpos : 0 < schedPhi φmin q wmax (j + 1) :=
      lt_of_lt_of_le hφ0 ((target_ge φmin q hφ1 hq0 _).trans hφ)
    refine ⟨?_, ?_, ?_⟩
    · rw [hD]
      have : (0 : ℝ) ≤ (schedB φmin q (j + 1) (schedD φmin q wmax (j + 1))
          (schedPhi φmin q wmax (j + 1)) : ℝ) := Nat.cast_nonneg _
      linarith
    · rw [hP]
      exact hadm.2.2
    · rw [hP]
      exact (phiNext_le _ _ _ hd0 hφpos (Nat.cast_nonneg _)).trans hφ1'

/-- The explicit buffer is at most `(K + 2) d q^{-j}`. -/
lemma bExp_le (φmin q : ℝ) (hφ0 : 0 < φmin) (hφ1 : φmin < 1) (hq0 : 0 < q) (hq1 : q < 1)
    (j : ℕ) (d φ : ℝ) (hd : 1 ≤ d) (hφ : phiTarget φmin q (j + 1) ≤ φ) (hφ1' : φ ≤ 1) :
    (bExp φmin q (j + 1) d φ : ℝ) ≤
      (3 / ((1 - φmin) * (1 - q) * φmin) + 2) * d * (1 / q) ^ j := by
  set K := 3 / ((1 - φmin) * (1 - q) * φmin) with hK
  set Q := (1 / q) ^ j with hQ
  have hφm : φmin ≤ φ := (target_ge φmin q hφ1 hq0 _).trans hφ
  have hφpos : 0 < φ := lt_of_lt_of_le hφ0 hφm
  set c := (1 - φmin) * (1 - q) * q ^ j with hc
  have hcpos : 0 < c := mul_pos (mul_pos (by linarith) (by linarith)) (pow_pos hq0 _)
  set g := φ - phiTarget φmin q (j + 1 + 1) with hg
  have hgc : c ≤ g := by
    have h1 := target_diff φmin q j
    rw [hg, hc]; linarith
  have hQ1 : 1 ≤ Q := one_le_pow₀ (by rw [le_div_iff₀ hq0]; linarith)
  have hden : 0 < (1 - φmin) * (1 - q) * φmin := mul_pos (mul_pos (by linarith) (by linarith)) hφ0
  have hprod_le : (1 - φmin) * (1 - q) ≤ 1 := by nlinarith
  have hK3 : 3 / φmin ≤ K := by
    rw [hK]
    apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
    nlinarith
  have hK1 : 1 ≤ K := by
    have : 3 ≤ 3 / φmin := by rw [le_div_iff₀ hφ0]; linarith
    linarith
  have hqq : (1 / q) ^ j * q ^ j = 1 := by
    rw [← mul_pow, one_div, inv_mul_cancel₀ hq0.ne', one_pow]
  have hKc : K * Q * (c * φmin) = 3 := by
    calc K * Q * (c * φmin)
        = (3 / ((1 - φmin) * (1 - q) * φmin)) * ((1 - φmin) * (1 - q) * φmin) *
            ((1 / q) ^ j * q ^ j) := by rw [hK, hQ, hc]; ring
      _ = 3 := by rw [div_mul_cancel₀ _ hden.ne', hqq, mul_one]
  have hgpos : 0 < g := lt_of_lt_of_le hcpos hgc
  have hB : max d (max (2 * d / φ) ((φ + 2) * d / (g * φ))) ≤ K * d * Q := by
    have hdQ : d ≤ K * d * Q := by
      have : 1 ≤ K * Q := one_le_mul_of_one_le_of_one_le hK1 hQ1
      nlinarith
    apply max_le hdQ
    apply max_le
    · rw [div_le_iff₀ hφpos]
      have h2 : 2 ≤ K * Q * φ := by
        have : 3 ≤ K * φ := by
          rw [div_le_iff₀ hφ0] at hK3
          nlinarith
        nlinarith
      nlinarith
    · rw [div_le_iff₀ (mul_pos hgpos hφpos)]
      have hge : K * Q * (c * φmin) ≤ K * Q * (g * φ) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact mul_le_mul hgc hφm hφ0.le (by linarith)
      have : (φ + 2) * d ≤ 3 * d := by nlinarith
      nlinarith
  have hceil : (bExp φmin q (j + 1) d φ : ℝ) ≤
      max d (max (2 * d / φ) ((φ + 2) * d / (g * φ))) + 2 := by
    unfold bExp
    rw [← hg]
    push_cast
    have h0 : 0 ≤ max d (max (2 * d / φ) ((φ + 2) * d / (g * φ))) :=
      le_trans (by linarith) (le_max_left _ _)
    have := Nat.ceil_lt_add_one h0
    linarith
  have hdQ1 : 1 ≤ d * Q := one_le_mul_of_one_le_of_one_le hd hQ1
  nlinarith

end PSBS37

open PSBS37 in
/-- Lemma S37 (arXiv:2609.12262v1, p. 45), upper bound on the scheduled parameters: for
`0 < φ_min < 1`, `0 < q < 1` and `w_max > 0`, the sequences `d^V_k`, `b^V_k` of the finite-size
schedule grow at most as `exp[O(k²)]`: there is `C` (depending on `φ_min, q, w_max`) with
`d^V_k ≤ exp(C k²)` and `b^V_k ≤ exp(C k²)` for every `k ≥ 1`. -/
theorem solution (φmin q wmax : ℝ) (hφ0 : 0 < φmin) (hφ1 : φmin < 1) (hq0 : 0 < q)
    (hq1 : q < 1) (hw : 0 < wmax) :
    ∃ C : ℝ, ∀ k : ℕ, 1 ≤ k →
      schedD φmin q wmax k ≤ Real.exp (C * (k : ℝ) ^ 2) ∧
      schedBV φmin q wmax k ≤ Real.exp (C * (k : ℝ) ^ 2) := by
  set K := 3 / ((1 - φmin) * (1 - q) * φmin) with hK
  set M := 3 + 4 * (K + 2) + 2 * wmax with hM
  set A := max (max M (1 / q)) (wmax + 1) with hA
  have hKpos : 0 < K := by
    rw [hK]; apply div_pos (by norm_num)
    exact mul_pos (mul_pos (by linarith) (by linarith)) hφ0
  have hAM : M ≤ A := (le_max_left _ _).trans (le_max_left _ _)
  have hAq : 1 / q ≤ A := (le_max_right _ _).trans (le_max_left _ _)
  have hAw : wmax + 1 ≤ A := le_max_right _ _
  have hA1 : 1 ≤ A := by linarith
  have hApos : 0 < A := by linarith
  have hQA : ∀ j : ℕ, (1 / q) ^ j ≤ A ^ j := fun j =>
    pow_le_pow_left₀ (by positivity) hAq j
  have hQ1 : ∀ j : ℕ, 1 ≤ (1 / q) ^ j := fun j =>
    one_le_pow₀ (by rw [le_div_iff₀ hq0]; linarith)
  -- bounds on the buffers
  have hb : ∀ j : ℕ, (schedB φmin q (j + 1) (schedD φmin q wmax (j + 1))
      (schedPhi φmin q wmax (j + 1)) : ℝ) ≤ (K + 2) * schedD φmin q wmax (j + 1) * (1 / q) ^ j := by
    intro j
    obtain ⟨hd, hφ, hφ1'⟩ := invariant φmin q wmax hφ0 hφ1 hq0 hq1 hw j
    have hd0 : 0 < schedD φmin q wmax (j + 1) := by linarith
    have h1 := schedB_le φmin q (j + 1) _ _ _ (Nat.succ_pos _)
      (adm_explicit φmin q hφ0 hφ1 hq0 hq1 j _ _ hd0 hφ)
    have h2 := bExp_le φmin q hφ0 hφ1 hq0 hq1 j _ _ hd hφ hφ1'
    calc (schedB φmin q (j + 1) (schedD φmin q wmax (j + 1)) (schedPhi φmin q wmax (j + 1)) : ℝ)
        ≤ (bExp φmin q (j + 1) (schedD φmin q wmax (j + 1)) (schedPhi φmin q wmax (j + 1)) : ℝ) := by
          exact_mod_cast h1
      _ ≤ _ := h2
  -- bound on d
  have hD : ∀ j : ℕ, schedD φmin q wmax (j + 1) ≤ A ^ ((j + 1) ^ 2) := by
    intro j
    induction j with
    | zero =>
      show wmax + 1 ≤ A ^ ((0 + 1) ^ 2)
      simp only [zero_add, one_pow, pow_one]
      exact hAw
    | succ j ih =>
      obtain ⟨hd, _, _⟩ := invariant φmin q wmax hφ0 hφ1 hq0 hq1 hw j
      have hrec := (state_succ φmin q wmax j).1
      have hbj := hb j
      have hQ := hQ1 j
      set d := schedD φmin q wmax (j + 1) with hd_def
      set Q := (1 / q) ^ j with hQ_def
      have hdQ1 : 1 ≤ d * Q := one_le_mul_of_one_le_of_one_le hd hQ
      have hstep : schedD φmin q wmax (j + 2) ≤ M * d * Q := by
        rw [hrec, hM]
        nlinarith
      have hMdQ : M * d * Q ≤ A * A ^ ((j + 1) ^ 2) * A ^ j := by
        have hM0 : 0 ≤ M := by rw [hM]; linarith
        have h1 : M * d ≤ A * A ^ ((j + 1) ^ 2) :=
          mul_le_mul hAM ih (by linarith) hApos.le
        have h2 := hQA j
        exact mul_le_mul h1 h2 (by linarith) (by positivity)
      have hpow : A * A ^ ((j + 1) ^ 2) * A ^ j ≤ A ^ ((j + 1 + 1) ^ 2) := by
        rw [← pow_succ', ← pow_add]
        apply pow_le_pow_right₀ hA1
        nlinarith
      show schedD φmin q wmax (j + 2) ≤ A ^ ((j + 1 + 1) ^ 2)
      linarith
  refine ⟨2 * Real.log A, ?_⟩
  intro k hk
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  have hexp : Real.exp (2 * Real.log A * ((j + 1 : ℕ) : ℝ) ^ 2) = A ^ (2 * (j + 1) ^ 2) := by
    rw [show 2 * Real.log A * ((j + 1 : ℕ) : ℝ) ^ 2 = ((2 * (j + 1) ^ 2 : ℕ) : ℝ) * Real.log A by
      push_cast; ring]
    rw [Real.exp_nat_mul, Real.exp_log hApos]
  rw [hexp]
  have hmono : A ^ ((j + 1) ^ 2) ≤ A ^ (2 * (j + 1) ^ 2) :=
    pow_le_pow_right₀ hA1 (by nlinarith)
  refine ⟨(hD j).trans hmono, ?_⟩
  unfold schedBV
  have hbj := hb j
  obtain ⟨hd, _, _⟩ := invariant φmin q wmax hφ0 hφ1 hq0 hq1 hw j
  have hK2 : K + 2 ≤ A := by
    have : K + 2 ≤ M := by rw [hM]; linarith
    linarith
  calc (schedB φmin q (j + 1) (schedD φmin q wmax (j + 1)) (schedPhi φmin q wmax (j + 1)) : ℝ)
      ≤ (K + 2) * schedD φmin q wmax (j + 1) * (1 / q) ^ j := hbj
    _ ≤ A * A ^ ((j + 1) ^ 2) * A ^ j := by
        have h1 : (K + 2) * schedD φmin q wmax (j + 1) ≤ A * A ^ ((j + 1) ^ 2) :=
          mul_le_mul hK2 (hD j) (by linarith) hApos.le
        exact mul_le_mul h1 (hQA j) (by linarith [hQ1 j]) (by positivity)
    _ ≤ A ^ (2 * (j + 1) ^ 2) := by
        rw [← pow_succ', ← pow_add]
        apply pow_le_pow_right₀ hA1
        nlinarith
