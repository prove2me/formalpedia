-- Prove2me | solution 1 for PrettyGoodShadow.theorem_4_2
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-18T01:54:56.662427+00:00
-- url     : https://prove2.me/submissions/4f5d19a6-1ed4-4d54-bd82-e9240a4d670c

import Mathlib
import Definitions.hex_a1.hex_50.Def_WildeQIT_IsDensityOperator
import Definitions.hex_f2.hex_89.Def_QAlgorithms_Defs_Ensemble
import Definitions.hex_7c.hex_d4.Def_PrettyGoodShadow_failureProb
import Theorems.hex_ec.hex_30.Thm_PrettyGoodShadow_median_bound
import Theorems.hex_f2.hex_72.Thm_PrettyGoodShadow_copy_accounting

set_option autoImplicit false

open scoped Matrix.Norms.L2Operator

open PrettyGoodShadow
open ShadowTomography.UpperBound (tensorPow)

namespace PG42

lemma log_four_thirds : (1 / 4 : ℝ) ≤ Real.log (4 / 3) := by
  rw [Real.le_log_iff_exp_le (by norm_num)]
  have h1 := Real.add_one_le_exp (-(1 / 4 : ℝ))
  have h2 : Real.exp (1 / 4) * Real.exp (-(1 / 4)) = 1 := by rw [← Real.exp_add]; norm_num
  nlinarith [Real.exp_pos (1 / 4 : ℝ), Real.exp_pos (-(1 / 4 : ℝ))]

lemma params (m : ℕ) (hm : 1 ≤ m) (ε δ : ℝ) (hε : 0 < ε) (hε2 : ε ≤ 2) (hδ : 0 < δ)
    (hδ1 : δ < 1) :
    ∃ k T R : ℕ, Admissible m ε δ k T R ∧
      ((R * (k * (2 * T - 1)) : ℕ) : ℝ) ≤
        746928 * Real.log (2 * (m : ℝ)) * Real.log (2 * (m : ℝ) / δ) / ε ^ 2 := by
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hl2 : (1 / 2 : ℝ) < Real.log 2 := by have := Real.log_two_gt_d9; linarith
  have hL1 : Real.log 2 ≤ Real.log (2 * (m : ℝ)) := Real.log_le_log (by norm_num) (by linarith)
  have hmδ : 1 < (m : ℝ) / δ := by rw [lt_div_iff₀ hδ]; linarith
  have hL2 : Real.log 2 ≤ Real.log (2 * (m : ℝ) / δ) :=
    Real.log_le_log (by norm_num) (by rw [le_div_iff₀ hδ]; nlinarith)
  have hlmδ : 0 ≤ Real.log ((m : ℝ) / δ) := Real.log_nonneg hmδ.le
  have hl43 := log_four_thirds
  have hl43pos : 0 < Real.log (4 / 3) := by linarith
  have h16pos : (0 : ℝ) < 16 * m := by positivity
  have hlog16 : 0 < Real.log (16 * (m : ℝ)) := Real.log_pos (by linarith)
  set k := ⌈48 / ε ^ 2⌉₊ with hk
  set T := ⌈128 * Real.log (16 * (m : ℝ))⌉₊ with hT
  set j := ⌈Real.log ((m : ℝ) / δ) / Real.log (4 / 3)⌉₊ with hj
  have hTpos : 1 ≤ T := Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr (by positivity)).ne'
  refine ⟨k, T, 2 * j + 1, ⟨Nat.le_ceil _, hTpos, ?_, odd_two_mul_add_one j, ?_⟩, ?_⟩
  · have hT1 : 128 * Real.log (16 * (m : ℝ)) ≤ (T : ℝ) := Nat.le_ceil _
    have h := Real.exp_le_exp.mpr (show -(T : ℝ) / 128 ≤ -Real.log (16 * (m : ℝ)) by linarith)
    rw [Real.exp_neg, Real.exp_log h16pos] at h
    have hm0 : (0 : ℝ) < m := by linarith
    calc 2 * (m : ℝ) * Real.exp (-(T : ℝ) / 128) ≤ 2 * (m : ℝ) * (16 * (m : ℝ))⁻¹ := by gcongr
      _ = 1 / 8 := by field_simp; ring
  · have hj1 : Real.log ((m : ℝ) / δ) / Real.log (4 / 3) ≤ (j : ℝ) := Nat.le_ceil _
    have hjl : Real.log ((m : ℝ) / δ) ≤ j * Real.log (4 / 3) := by
      rwa [div_le_iff₀ hl43pos] at hj1
    have hpow : (m : ℝ) / δ ≤ (4 / 3 : ℝ) ^ j := by
      have h := Real.exp_le_exp.mpr hjl
      rwa [Real.exp_log (by positivity), Real.exp_nat_mul, Real.exp_log (by norm_num)] at h
    have hs : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    have e : (Real.sqrt 3 / 2) ^ (2 * j + 1) = (Real.sqrt 3 / 2) * (3 / 4 : ℝ) ^ j := by
      rw [pow_succ, pow_mul, div_pow, hs]; ring
    have hs1 : Real.sqrt 3 / 2 ≤ 1 := by
      rw [div_le_one (by norm_num)]
      nlinarith [Real.sqrt_nonneg 3]
    have hs0 : 0 ≤ Real.sqrt 3 / 2 := by positivity
    have h34 : (3 / 4 : ℝ) ^ j * (4 / 3 : ℝ) ^ j = 1 := by rw [← mul_pow]; norm_num
    have hmle : (m : ℝ) ≤ δ * (4 / 3 : ℝ) ^ j := by rwa [div_le_iff₀ hδ, mul_comm] at hpow
    have hp34 : 0 ≤ (3 / 4 : ℝ) ^ j := by positivity
    calc (m : ℝ) * (Real.sqrt 3 / 2) ^ (2 * j + 1) = m * ((Real.sqrt 3 / 2) * (3 / 4 : ℝ) ^ j) := by
          rw [e]
      _ ≤ m * (3 / 4 : ℝ) ^ j := by
          gcongr
          calc Real.sqrt 3 / 2 * (3 / 4 : ℝ) ^ j ≤ 1 * (3 / 4 : ℝ) ^ j := by gcongr
            _ = (3 / 4 : ℝ) ^ j := one_mul _
      _ ≤ δ * (4 / 3 : ℝ) ^ j * (3 / 4 : ℝ) ^ j := by gcongr
      _ = δ := by rw [mul_assoc, mul_comm ((4 / 3 : ℝ) ^ j), h34, mul_one]
  · have hk1 : (k : ℝ) < 48 / ε ^ 2 + 1 := Nat.ceil_lt_add_one (by positivity)
    have h4 : (1 : ℝ) ≤ 4 / ε ^ 2 := by rw [le_div_iff₀ (by positivity)]; nlinarith
    have hkb : (k : ℝ) ≤ 52 / ε ^ 2 := by
      have : (52 : ℝ) / ε ^ 2 = 48 / ε ^ 2 + 4 / ε ^ 2 := by ring
      linarith
    have hT1 : (T : ℝ) < 128 * Real.log (16 * (m : ℝ)) + 1 := Nat.ceil_lt_add_one (by positivity)
    have h16 : Real.log (16 * (m : ℝ)) ≤ 4 * Real.log (2 * m) := by
      have e1 : Real.log (16 * (m : ℝ)) = Real.log 8 + Real.log (2 * m) := by
        rw [← Real.log_mul (by norm_num) (by positivity)]; ring_nf
      have h8 : Real.log 8 = 3 * Real.log 2 := by
        rw [show (8 : ℝ) = 2 ^ 3 by norm_num, Real.log_pow]; push_cast; ring
      linarith
    have hTb : ((2 * T - 1 : ℕ) : ℝ) ≤ 1026 * Real.log (2 * m) := by
      rw [Nat.cast_sub (by omega), Nat.cast_mul]
      push_cast
      linarith
    have hj2 : (j : ℝ) < Real.log ((m : ℝ) / δ) / Real.log (4 / 3) + 1 :=
      Nat.ceil_lt_add_one (div_nonneg hlmδ hl43pos.le)
    have hdiv : Real.log ((m : ℝ) / δ) / Real.log (4 / 3) ≤ 4 * Real.log ((m : ℝ) / δ) := by
      rw [div_le_iff₀ hl43pos]; nlinarith
    have hmδ2 : Real.log ((m : ℝ) / δ) ≤ Real.log (2 * m / δ) :=
      Real.log_le_log (by positivity) (by rw [mul_div_assoc]; linarith)
    have hRb : ((2 * j + 1 : ℕ) : ℝ) ≤ 14 * Real.log (2 * m / δ) := by
      push_cast; linarith
    have hT0 : (0 : ℝ) ≤ ((2 * T - 1 : ℕ) : ℝ) := Nat.cast_nonneg _
    have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg _
    rw [Nat.cast_mul, Nat.cast_mul]
    calc ((2 * j + 1 : ℕ) : ℝ) * ((k : ℝ) * ((2 * T - 1 : ℕ) : ℝ))
        ≤ (14 * Real.log (2 * m / δ)) * ((52 / ε ^ 2) * (1026 * Real.log (2 * m))) := by
          gcongr
          · linarith
      _ = 746928 * Real.log (2 * (m : ℝ)) * Real.log (2 * (m : ℝ) / δ) / ε ^ 2 := by ring

lemma partA {L d : Type} [Fintype L] [Fintype d] [DecidableEq d] (ρ : L → Matrix d d ℂ)
    (hρ : ∀ x, WildeQIT.IsDensityOperator (ρ x)) (p : L → ℝ) (hp0 : ∀ x, 0 ≤ p x)
    (hp1 : ∑ x, p x = 1) (m : ℕ) (hm : 1 ≤ m) (O : Fin m → Matrix d d ℂ)
    (hOh : ∀ i, (O i).IsHermitian) (hOn : ∀ i, ‖O i‖ ≤ 1) (ε δ : ℝ) (hε : 0 < ε) (k T R : ℕ)
    (hA : Admissible m ε δ k T R) : failureProb p ρ O ε k T R ≤ δ := by
  obtain ⟨hk, hT, hTm, hR, hRδ⟩ := hA
  have hk1 : 1 ≤ k := by
    have : (0 : ℝ) < k := lt_of_lt_of_le (by positivity) hk
    exact Nat.one_le_iff_ne_zero.mpr (by exact_mod_cast this.ne')
  exact ((median_bound ρ hρ p hp0 hp1 m hm O hOh hOn ε hε k T R hk1 hT hR).2 hk hTm).2.trans hRδ

end PG42

namespace PG42

open scoped Kronecker ComplexOrder

variable {d : Type} [Fintype d] [DecidableEq d]

lemma tensorPow_trace (ρ : Matrix d d ℂ) (hρ : ρ.trace = 1) (n : ℕ) :
    (tensorPow ρ n).trace = 1 := by
  simp only [Matrix.trace, Matrix.diag, tensorPow]
  rw [← Fintype.prod_sum (fun (_ : Fin n) (e : d) => ρ e e)]
  have : ∑ e, ρ e e = 1 := hρ
  rw [this, Finset.prod_const_one]

/-- Splitting `n` copies into the first `n0` and the rest. -/
def splitE (n0 n : ℕ) (h : n0 ≤ n) : (Fin n → d) ≃ (Fin n0 → d) × (Fin (n - n0) → d) :=
  (Equiv.arrowCongr ((finCongr (by omega : n = n0 + (n - n0))).trans finSumFinEquiv.symm)
    (Equiv.refl d)).trans (Equiv.sumArrowEquivProdArrow _ _ _)

lemma tensorPow_split (ρ : Matrix d d ℂ) (n0 n : ℕ) (h : n0 ≤ n) :
    tensorPow ρ n = (tensorPow ρ n0 ⊗ₖ tensorPow ρ (n - n0)).submatrix (splitE n0 n h)
      (splitE n0 n h) := by
  ext a b
  simp only [Matrix.submatrix_apply, Matrix.kroneckerMap_apply, tensorPow, splitE,
    Equiv.trans_apply, Equiv.sumArrowEquivProdArrow_apply_fst,
    Equiv.sumArrowEquivProdArrow_apply_snd, Equiv.arrowCongr_apply, Function.comp_apply,
    Equiv.refl_apply]
  rw [← Fintype.prod_sum_type (fun s => ρ (a (((finCongr (by omega : n = n0 + (n - n0))).trans
    finSumFinEquiv.symm).symm s)) (b (((finCongr (by omega : n = n0 + (n - n0))).trans
    finSumFinEquiv.symm).symm s)))]
  exact (Equiv.prod_comp ((finCongr (by omega : n = n0 + (n - n0))).trans
    finSumFinEquiv.symm).symm (fun j => ρ (a j) (b j))).symm

/-- Extending a measurement on `n0` copies to `n` copies (ignoring the rest). -/
def extN {Z : Type} (n0 n : ℕ) (h : n0 ≤ n) (N0 : Z → Matrix (Fin n0 → d) (Fin n0 → d) ℂ) :
    Z → Matrix (Fin n → d) (Fin n → d) ℂ :=
  fun z => (N0 z ⊗ₖ (1 : Matrix (Fin (n - n0) → d) (Fin (n - n0) → d) ℂ)).submatrix
    (splitE n0 n h) (splitE n0 n h)

lemma trace_submatrix_equiv' {α β : Type} [Fintype α] [Fintype β] (M : Matrix β β ℂ) (e : α ≃ β) :
    (M.submatrix e e).trace = M.trace := by
  simp only [Matrix.trace, Matrix.diag, Matrix.submatrix_apply]
  exact e.sum_comp (fun i => M i i)

lemma extN_trace {Z : Type} (n0 n : ℕ) (h : n0 ≤ n) (N0 : Z → Matrix (Fin n0 → d) (Fin n0 → d) ℂ)
    (ρ : Matrix d d ℂ) (hρ : ρ.trace = 1) (z : Z) :
    (extN n0 n h N0 z * tensorPow ρ n).trace = (N0 z * tensorPow ρ n0).trace := by
  rw [tensorPow_split ρ n0 n h, extN, Matrix.submatrix_mul_equiv, trace_submatrix_equiv',
    ← Matrix.mul_kronecker_mul, Matrix.trace_kronecker, Matrix.one_mul, tensorPow_trace ρ hρ,
    mul_one]

lemma extN_povm {Z : Type} [Fintype Z] (n0 n : ℕ) (h : n0 ≤ n)
    (N0 : Z → Matrix (Fin n0 → d) (Fin n0 → d) ℂ) (hN0 : QAlgorithms.IsPOVM N0) :
    QAlgorithms.IsPOVM (extN n0 n h N0) := by
  refine ⟨fun z => ?_, ?_⟩
  · exact ((hN0.1 z).kronecker Matrix.PosSemidef.one).submatrix _
  · have e1 : ∑ z, extN n0 n h N0 z = ((∑ z, N0 z) ⊗ₖ
        (1 : Matrix (Fin (n - n0) → d) (Fin (n - n0) → d) ℂ)).submatrix (splitE n0 n h)
          (splitE n0 n h) := by
      ext a b
      simp only [extN, Matrix.sum_apply, Matrix.submatrix_apply, Matrix.kroneckerMap_apply,
        Finset.sum_mul]
    rw [e1, hN0.2, Matrix.one_kronecker_one, Matrix.submatrix_one_equiv]

end PG42

namespace PG42

open scoped Kronecker ComplexOrder

/-- The per-instance identity: the success mass of the median decoder equals one minus the
failure mass of the boosted algorithm. -/
lemma success_eq {L d : Type} [Fintype L] [Fintype d] [DecidableEq d] {m : ℕ}
    (ρ : L → Matrix d d ℂ) (hρ : ∀ x, WildeQIT.IsDensityOperator (ρ x)) (p : L → ℝ)
    (O : Fin m → Matrix d d ℂ) (ε : ℝ) (k T R : ℕ)
    (N0 : (Fin R → ↥(Finset.Ico T (2 * T)) × L) →
        Matrix (Fin (R * (k * (2 * T - 1))) → d) (Fin (R * (k * (2 * T - 1))) → d) ℂ)
    (hN0 : QAlgorithms.IsPOVM N0) (x : L)
    (hlaw : ∀ z : Fin R → ↥(Finset.Ico T (2 * T)) × L,
        (N0 z * tensorPow (ρ x) (R * (k * (2 * T - 1)))).trace.re =
          ∏ r : Fin R, (T : ℝ)⁻¹ *
            pgmLaw (prior p ρ O ε k T r) ρ (k * ((z r).1 : ℕ)) x (z r).2) :
    ∑ z : Fin R → ↥(Finset.Ico T (2 * T)) × L,
        (if (∀ i, |medianOdd (fun r => obs (O i) (ρ (z r).2)) - obs (O i) (ρ x)| ≤ ε) then
          (N0 z * tensorPow (ρ x) (R * (k * (2 * T - 1)))).trace.re else 0) =
      1 - ∑ y : Fin R → L with
          (∃ i, ε < |medianOdd (fun r => obs (O i) (ρ (y r))) - obs (O i) (ρ x)|),
        ∏ r : Fin R, alg1Law (prior p ρ O ε k T r) ρ k T x (y r) := by
  classical
  set W : (Fin R → ↥(Finset.Ico T (2 * T)) × L) → ℝ := fun z =>
    (N0 z * tensorPow (ρ x) (R * (k * (2 * T - 1)))).trace.re with hW
  set bad : (Fin R → L) → Prop := fun y =>
    ∃ i, ε < |medianOdd (fun r => obs (O i) (ρ (y r))) - obs (O i) (ρ x)| with hbad
  -- total mass
  have htot : ∑ z, W z = 1 := by
    simp only [hW]
    rw [← Complex.re_sum, ← Matrix.trace_sum, ← Finset.sum_mul, hN0.2, Matrix.one_mul,
      tensorPow_trace (ρ x) (hρ x).2, Complex.one_re]
  -- good = not bad
  have hgb : ∀ z : Fin R → ↥(Finset.Ico T (2 * T)) × L, (∀ i, |medianOdd (fun r => obs (O i) (ρ (z r).2)) -
      obs (O i) (ρ x)| ≤ ε) ↔ ¬ bad (fun r => (z r).2) := by
    intro z
    simp only [hbad, not_exists, not_lt]
  have hsplit : ∑ z, (if (∀ i, |medianOdd (fun r => obs (O i) (ρ (z r).2)) - obs (O i) (ρ x)| ≤ ε)
      then W z else 0) = ∑ z, W z - ∑ z, (if bad (fun r => (z r).2) then W z else 0) := by
    rw [eq_sub_iff_add_eq, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun z _ => ?_
    by_cases hz : bad (fun r => (z r).2)
    · rw [if_neg (fun h => ((hgb z).mp h) hz), if_pos hz, zero_add]
    · rw [if_pos ((hgb z).mpr hz), if_neg hz, add_zero]
  -- the bad mass as a product law
  have hbadsum : ∑ z, (if bad (fun r => (z r).2) then W z else 0) =
      ∑ y, (if bad y then ∏ r : Fin R, alg1Law (prior p ρ O ε k T r) ρ k T x (y r) else 0) := by
    have e1 : ∀ z : Fin R → ↥(Finset.Ico T (2 * T)) × L, W z = ∏ r : Fin R, (T : ℝ)⁻¹ *
        pgmLaw (prior p ρ O ε k T r) ρ (k * ((z r).1 : ℕ)) x (z r).2 := hlaw
    simp only [e1]
    rw [← (Equiv.arrowProdEquivProdArrow (Fin R) (fun _ => ↥(Finset.Ico T (2 * T)))
      (fun _ => L)).symm.sum_comp, Fintype.sum_prod_type]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ => ?_
    have e2 : ∀ t : Fin R → ↥(Finset.Ico T (2 * T)), (fun r => ((Equiv.arrowProdEquivProdArrow (Fin R)
        (fun _ => ↥(Finset.Ico T (2 * T))) (fun _ => L)).symm (t, y) r).2) = y := fun t => rfl
    have e3 : ∀ (t : Fin R → ↥(Finset.Ico T (2 * T))) (r : Fin R), ((Equiv.arrowProdEquivProdArrow
        (Fin R) (fun _ => ↥(Finset.Ico T (2 * T))) (fun _ => L)).symm (t, y) r) = (t r, y r) :=
      fun t r => rfl
    simp only [e2, e3]
    split_ifs with hy
    · rw [← Fintype.prod_sum (fun (r : Fin R) (a : ↥(Finset.Ico T (2 * T))) => (T : ℝ)⁻¹ *
        pgmLaw (prior p ρ O ε k T r) ρ (k * (a : ℕ)) x (y r))]
      refine Finset.prod_congr rfl fun r _ => ?_
      unfold alg1Law
      rw [← Finset.mul_sum]
      congr 1
      exact Finset.sum_coe_sort (Finset.Ico T (2 * T)) (fun t => pgmLaw (prior p ρ O ε k T r) ρ (k * t) x (y r))
    · simp
  rw [hsplit, htot, hbadsum, Finset.sum_filter]

end PG42

namespace PG42

lemma partC2 {L d : Type} [Fintype L] [Fintype d] [DecidableEq d] (ρ : L → Matrix d d ℂ)
    (hρ : ∀ x, WildeQIT.IsDensityOperator (ρ x)) (p : L → ℝ) (hp0 : ∀ x, 0 ≤ p x)
    (hp1 : ∑ x, p x = 1) (m : ℕ) (hm : 1 ≤ m) (O : Fin m → Matrix d d ℂ)
    (hOh : ∀ i, (O i).IsHermitian) (hOn : ∀ i, ‖O i‖ ≤ 1) (ε δ : ℝ) (hε : 0 < ε) (k T R : ℕ)
    (hA : Admissible m ε δ k T R) (n : ℕ) (hn : R * (k * (2 * T - 1)) ≤ n) :
    ∃ (Z : Type) (_ : Fintype Z) (N : Z → Matrix (Fin n → d) (Fin n → d) ℂ)
      (g : Z → Fin m → ℝ), QAlgorithms.IsPOVM N ∧
      1 - δ ≤ ∑ x, p x * ∑ z with (∀ i, |g z i - obs (O i) (ρ x)| ≤ ε),
        (N z * tensorPow (ρ x) n).trace.re := by
  have hk1 : 1 ≤ k := by
    have : (0 : ℝ) < k := lt_of_lt_of_le (by positivity) hA.1
    exact Nat.one_le_iff_ne_zero.mpr (by exact_mod_cast this.ne')
  obtain ⟨N0, hN0, hlaw⟩ := copy_accounting ρ hρ p hp0 hp1 O ε k T R hk1 hA.2.1
  refine ⟨Fin R → ↥(Finset.Ico T (2 * T)) × L, inferInstance, extN _ n hn N0,
    fun z i => medianOdd (fun r => obs (O i) (ρ (z r).2)), extN_povm _ n hn N0 hN0, ?_⟩
  have hfail := partA ρ hρ p hp0 hp1 m hm O hOh hOn ε δ hε k T R hA
  have key : ∀ x, p x * ∑ z with (∀ i, |medianOdd (fun r => obs (O i) (ρ (z r).2)) -
      obs (O i) (ρ x)| ≤ ε), (extN _ n hn N0 z * tensorPow (ρ x) n).trace.re =
      p x * (1 - ∑ y : Fin R → L with
        (∃ i, ε < |medianOdd (fun r => obs (O i) (ρ (y r))) - obs (O i) (ρ x)|),
          ∏ r : Fin R, alg1Law (prior p ρ O ε k T r) ρ k T x (y r)) := by
    intro x
    rcases (hp0 x).eq_or_lt with h0 | hpos
    · rw [← h0, zero_mul, zero_mul]
    · congr 1
      rw [Finset.sum_filter]
      simp only [extN_trace _ n hn N0 (ρ x) (hρ x).2]
      exact success_eq ρ hρ p O ε k T R N0 hN0 x (hlaw x hpos)
  rw [Finset.sum_congr rfl (fun x _ => key x)]
  unfold failureProb at hfail
  simp only [mul_sub, mul_one, Finset.sum_sub_distrib, hp1]
  linarith

end PG42

namespace PG42

open scoped Kronecker ComplexOrder

variable {d : Type} [Fintype d] [DecidableEq d]

lemma eig_bound (O : Matrix d d ℂ) (hO : O.IsHermitian) (hOn : ‖O‖ ≤ 1) (i : d) :
    |hO.eigenvalues i| ≤ 1 := by
  rw [hO.eigenvalues_eq i]
  have hx : ‖hO.eigenvectorBasis i‖ = 1 := hO.eigenvectorBasis.orthonormal.1 i
  have hy : ‖(EuclideanSpace.equiv d ℂ).symm (O.mulVec (hO.eigenvectorBasis i))‖ ≤ 1 := by
    calc ‖(EuclideanSpace.equiv d ℂ).symm (O.mulVec (hO.eigenvectorBasis i))‖
        ≤ ‖O‖ * ‖hO.eigenvectorBasis i‖ := Matrix.l2_opNorm_mulVec O _
      _ ≤ 1 := by rw [hx, mul_one]; exact hOn
  have e : star ⇑(hO.eigenvectorBasis i) ⬝ᵥ (O.mulVec ⇑(hO.eigenvectorBasis i)) =
      inner ℂ (hO.eigenvectorBasis i) ((EuclideanSpace.equiv d ℂ).symm (O.mulVec (hO.eigenvectorBasis i))) := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
    rfl
  rw [e]
  calc |RCLike.re (inner ℂ (hO.eigenvectorBasis i)
        ((EuclideanSpace.equiv d ℂ).symm (O.mulVec (hO.eigenvectorBasis i))))|
      ≤ ‖inner ℂ (hO.eigenvectorBasis i)
        ((EuclideanSpace.equiv d ℂ).symm (O.mulVec (hO.eigenvectorBasis i)))‖ := RCLike.abs_re_le_norm _
    _ ≤ ‖hO.eigenvectorBasis i‖ * ‖(EuclideanSpace.equiv d ℂ).symm (O.mulVec (hO.eigenvectorBasis i))‖ :=
        norm_inner_le_norm _ _
    _ ≤ 1 := by rw [hx, one_mul]; exact hy

/-- The eigenbasis distribution of a state. -/
noncomputable def qd (O : Matrix d d ℂ) (hO : O.IsHermitian) (ρ : Matrix d d ℂ) (e : d) : ℝ :=
  ((star (hO.eigenvectorUnitary : Matrix d d ℂ) * ρ * (hO.eigenvectorUnitary : Matrix d d ℂ)) e e).re

lemma qd_props (O : Matrix d d ℂ) (hO : O.IsHermitian) (ρ : Matrix d d ℂ)
    (hρ : WildeQIT.IsDensityOperator ρ) :
    (∀ e, 0 ≤ qd O hO ρ e) ∧ (∑ e, qd O hO ρ e = 1) ∧
    (∀ e, (star (hO.eigenvectorUnitary : Matrix d d ℂ) * ρ * (hO.eigenvectorUnitary : Matrix d d ℂ)) e e
      = (qd O hO ρ e : ℂ)) ∧
    obs O ρ = ∑ e, hO.eigenvalues e * qd O hO ρ e := by
  set U := (hO.eigenvectorUnitary : Matrix d d ℂ) with hU
  have hpsd : (star U * ρ * U).PosSemidef := by
    rw [Matrix.star_eq_conjTranspose]
    exact hρ.1.conjTranspose_mul_mul_same U
  have hdiag : ∀ e, 0 ≤ (star U * ρ * U) e e := fun e => hpsd.diag_nonneg
  have hreal : ∀ e, (star U * ρ * U) e e = (qd O hO ρ e : ℂ) := by
    intro e
    have h := Complex.nonneg_iff.mp (hdiag e)
    apply Complex.ext
    · simp [qd, hU]
    · simp only [Complex.ofReal_im]; exact h.2.symm
  have hUU : U * star U = 1 := Matrix.mem_unitaryGroup_iff.mp hO.eigenvectorUnitary.2
  refine ⟨fun e => (Complex.nonneg_iff.mp (hdiag e)).1, ?_, hreal, ?_⟩
  · have htr : (star U * ρ * U).trace = 1 := by
      rw [Matrix.trace_mul_cycle, hUU, Matrix.one_mul, hρ.2]
    have : ∑ e, ((qd O hO ρ e : ℝ) : ℂ) = 1 := by
      rw [← htr, Matrix.trace]
      exact Finset.sum_congr rfl fun e _ => (hreal e).symm
    exact_mod_cast this
  · unfold obs
    have hspec := hO.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at hspec
    conv_lhs => rw [hspec]
    have e1 : ((hO.eigenvectorUnitary : Matrix d d ℂ) * Matrix.diagonal (RCLike.ofReal ∘ hO.eigenvalues) *
        star (hO.eigenvectorUnitary : Matrix d d ℂ) * ρ).trace =
        (Matrix.diagonal (RCLike.ofReal ∘ hO.eigenvalues) * (star U * ρ * U)).trace := by
      rw [hU, Matrix.mul_assoc, Matrix.mul_assoc, Matrix.trace_mul_comm, Matrix.mul_assoc,
        Matrix.mul_assoc]
    rw [e1]
    simp only [Matrix.trace, Matrix.diag, Matrix.diagonal_mul, Function.comp_apply, hreal]
    rw [Complex.re_sum]
    refine Finset.sum_congr rfl fun e _ => ?_
    simp

end PG42

namespace PG42

variable {Ω : Type} [Fintype Ω]

/-- Expectation of a function of `n` i.i.d. samples. -/
def E (π : Ω → ℝ) {n : ℕ} (f : (Fin n → Ω) → ℝ) : ℝ := ∑ v : Fin n → Ω, (∏ b, π (v b)) * f v

lemma E_prod (π : Ω → ℝ) {n : ℕ} (F : Fin n → Ω → ℝ) :
    E π (fun v => ∏ b, F b (v b)) = ∏ b, ∑ x, π x * F b x := by
  unfold E
  rw [Fintype.prod_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [← Finset.prod_mul_distrib]

lemma E_one (π : Ω → ℝ) (hπ : ∑ x, π x = 1) {n : ℕ} : E π (fun _ : Fin n → Ω => (1 : ℝ)) = 1 := by
  have := E_prod π (n := n) (fun _ _ => (1 : ℝ))
  simp only [Finset.prod_const_one, mul_one, hπ] at this
  exact this

lemma E_add (π : Ω → ℝ) {n : ℕ} (f g : (Fin n → Ω) → ℝ) :
    E π (fun v => f v + g v) = E π f + E π g := by
  unfold E
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun v _ => ?_
  ring

lemma E_smul (π : Ω → ℝ) {n : ℕ} (c : ℝ) (f : (Fin n → Ω) → ℝ) :
    E π (fun v => c * f v) = c * E π f := by
  unfold E
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  ring

lemma E_sum (π : Ω → ℝ) {n : ℕ} {ι : Type} (s : Finset ι) (f : ι → (Fin n → Ω) → ℝ) :
    E π (fun v => ∑ i ∈ s, f i v) = ∑ i ∈ s, E π (f i) := by
  unfold E
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]

lemma E_mono (π : Ω → ℝ) (hπ0 : ∀ x, 0 ≤ π x) {n : ℕ} (f g : (Fin n → Ω) → ℝ)
    (h : ∀ v, f v ≤ g v) : E π f ≤ E π g := by
  unfold E
  refine Finset.sum_le_sum fun v _ => ?_
  exact mul_le_mul_of_nonneg_left (h v) (Finset.prod_nonneg fun b _ => hπ0 _)

/-- One coordinate. -/
lemma E_coord (π : Ω → ℝ) (hπ : ∑ x, π x = 1) {n : ℕ} (b0 : Fin n) (g : Ω → ℝ) :
    E π (fun v => g (v b0)) = ∑ x, π x * g x := by
  have := E_prod π (fun b x => if b = b0 then g x else 1)
  have e1 : (fun v : Fin n → Ω => ∏ b, (if b = b0 then g (v b) else 1)) = fun v => g (v b0) := by
    funext v
    rw [Finset.prod_ite_eq' Finset.univ b0 (fun b => g (v b))]
    simp
  rw [e1] at this
  rw [this]
  rw [Finset.prod_eq_single b0 (fun b _ hb => by simp [hb, hπ]) (by simp)]
  simp

/-- Two distinct coordinates. -/
lemma E_coord2 (π : Ω → ℝ) (hπ : ∑ x, π x = 1) {n : ℕ} (b0 b1 : Fin n) (hb : b0 ≠ b1)
    (g h : Ω → ℝ) :
    E π (fun v => g (v b0) * h (v b1)) = (∑ x, π x * g x) * ∑ x, π x * h x := by
  have := E_prod π (fun b x => (if b = b0 then g x else 1) * (if b = b1 then h x else 1))
  have e1 : (fun v : Fin n → Ω => ∏ b, ((if b = b0 then g (v b) else 1) *
      (if b = b1 then h (v b) else 1))) = fun v => g (v b0) * h (v b1) := by
    funext v
    rw [Finset.prod_mul_distrib, Finset.prod_ite_eq' Finset.univ b0 (fun b => g (v b)),
      Finset.prod_ite_eq' Finset.univ b1 (fun b => h (v b))]
    simp
  rw [e1] at this
  rw [this]
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ b0)]
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_erase.mpr ⟨hb.symm, Finset.mem_univ b1⟩)]
  rw [Finset.prod_eq_one (fun b hb' => by
    have h1 : b ≠ b1 := (Finset.mem_erase.mp hb').1
    have h0 : b ≠ b0 := (Finset.mem_erase.mp (Finset.mem_erase.mp hb').2).1
    simp [h0, h1, hπ])]
  simp [hb, Ne.symm hb]

/-- Variance of the sample mean. -/
lemma E_var (π : Ω → ℝ) (hπ : ∑ x, π x = 1) {n : ℕ} (hn : 0 < n) (X : Ω → ℝ) :
    E π (fun v : Fin n → Ω => ((∑ b, X (v b)) / n - ∑ x, π x * X x) ^ 2) =
      (∑ x, π x * (X x - ∑ y, π y * X y) ^ 2) / n := by
  set μ := ∑ x, π x * X x with hμ
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have e1 : (fun v : Fin n → Ω => ((∑ b, X (v b)) / n - μ) ^ 2) =
      fun v => (1 / (n : ℝ) ^ 2) * ∑ b, ∑ b', (X (v b) - μ) * (X (v b') - μ) := by
    funext v
    rw [← Finset.sum_mul_sum]
    have : (∑ b, X (v b)) / n - μ = (∑ b, (X (v b) - μ)) / n := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      field_simp
    rw [this]
    field_simp
  rw [e1, E_smul, E_sum]
  simp only [E_sum]
  have hd : ∑ x, π x * (X x - μ) = 0 := by
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hπ, one_mul, hμ]
    ring
  have hterm : ∀ b b' : Fin n, E π (fun v => (X (v b) - μ) * (X (v b') - μ)) =
      if b = b' then ∑ x, π x * (X x - μ) ^ 2 else 0 := by
    intro b b'
    by_cases hbb : b = b'
    · subst hbb
      rw [if_pos rfl]
      have := E_coord π hπ b (fun x => (X x - μ) ^ 2)
      rw [← this]
      congr 1
      funext v
      ring
    · rw [if_neg hbb, E_coord2 π hπ b b' hbb (fun x => X x - μ) (fun x => X x - μ), hd, zero_mul]
  simp only [hterm, Finset.sum_ite_eq, Finset.mem_univ, if_true, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  field_simp

end PG42

namespace PG42

open scoped Kronecker ComplexOrder

variable {d : Type} [Fintype d] [DecidableEq d]

/-- The product eigenvector `v_z(a) = ∏_j U(a_j, z_j)`. -/
noncomputable def pvec (U : Matrix d d ℂ) {n : ℕ} (z : Fin n → d) : (Fin n → d) → ℂ :=
  fun a => ∏ j, U (a j) (z j)

/-- Eigenbasis measurement of all copies, with an independent uniform label in `Fin J`. -/
noncomputable def measN (U : Matrix d d ℂ) (n J : ℕ) :
    (Fin n → d) × Fin J → Matrix (Fin n → d) (Fin n → d) ℂ :=
  fun zc => ((J : ℂ)⁻¹) • Matrix.vecMulVec (pvec U zc.1) (star (pvec U zc.1))

lemma prod_ite_eq_fun {n : ℕ} (a b : Fin n → d) :
    (∏ j, (if a j = b j then (1 : ℂ) else 0)) = if a = b then 1 else 0 := by
  by_cases h : a = b
  · subst h; simp
  · rw [if_neg h]
    obtain ⟨j, hj⟩ : ∃ j, a j ≠ b j := by
      by_contra hc; push Not at hc; exact h (funext hc)
    exact Finset.prod_eq_zero (Finset.mem_univ j) (if_neg hj)

lemma measN_povm (U : Matrix d d ℂ) (hU : U * star U = 1) (n J : ℕ) (hJ : 0 < J) :
    QAlgorithms.IsPOVM (measN U n J) := by
  refine ⟨fun zc => ?_, ?_⟩
  · refine (Matrix.posSemidef_vecMulVec_self_star _).smul ?_
    rw [← Complex.ofReal_natCast, ← Complex.ofReal_inv]
    exact Complex.zero_le_real.mpr (by positivity)
  · ext a b
    rw [Matrix.sum_apply, Fintype.sum_prod_type]
    simp only [measN, Matrix.smul_apply, Matrix.vecMulVec_apply, smul_eq_mul, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hJ' : (J : ℂ) ≠ 0 := by exact_mod_cast hJ.ne'
    have e1 : ∀ z : Fin n → d, (J : ℂ) * ((J : ℂ)⁻¹ * (pvec U z a * star (pvec U z) b)) =
        ∏ j, (U (a j) (z j) * star (U (b j) (z j))) := by
      intro z
      rw [← mul_assoc, mul_inv_cancel₀ hJ', one_mul, pvec, Pi.star_apply, pvec, star_prod,
        ← Finset.prod_mul_distrib]
    simp only [e1]
    rw [← Fintype.prod_sum (fun j e => U (a j) e * star (U (b j) e))]
    have e2 : ∀ j, ∑ e, U (a j) e * star (U (b j) e) = if a j = b j then 1 else 0 := by
      intro j
      have h := congrFun (congrFun hU (a j)) (b j)
      rw [Matrix.mul_apply, Matrix.one_apply] at h
      rw [← h]
      rfl
    simp only [e2, prod_ite_eq_fun, Matrix.one_apply]

lemma measN_trace (U : Matrix d d ℂ) (n J : ℕ) (ρ : Matrix d d ℂ) (zc : (Fin n → d) × Fin J) :
    (measN U n J zc * tensorPow ρ n).trace =
      (J : ℂ)⁻¹ * ∏ j, (star U * ρ * U) (zc.1 j) (zc.1 j) := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, measN, Matrix.smul_apply,
    Matrix.vecMulVec_apply, smul_eq_mul, tensorPow, pvec, Pi.star_apply, star_prod,
    Matrix.star_apply]
  have e1 : ∀ a b : Fin n → d, (J : ℂ)⁻¹ * ((∏ j, U (a j) (zc.1 j)) * ∏ j, star (U (b j) (zc.1 j))) *
      ∏ j, ρ (b j) (a j) = (J : ℂ)⁻¹ * ∏ j, (star (U (b j) (zc.1 j)) * ρ (b j) (a j) * U (a j) (zc.1 j)) := by
    intro a b
    rw [mul_assoc, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    congr 1
    refine Finset.prod_congr rfl fun j _ => ?_
    ring
  simp only [e1, ← Finset.mul_sum]
  congr 1
  have e2 : ∀ e : d, ∑ x, (∑ x_1, star (U x_1 e) * ρ x_1 x) * U x e =
      ∑ w : d × d, star (U w.2 e) * ρ w.2 w.1 * U w.1 e := by
    intro e
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.sum_mul]
  simp only [e2]
  symm
  rw [Fintype.prod_sum (fun j (w : d × d) => star (U w.2 (zc.1 j)) * ρ w.2 w.1 * U w.1 (zc.1 j))]
  rw [← (Equiv.arrowProdEquivProdArrow (Fin n) (fun _ => d) (fun _ => d)).symm.sum_comp,
    Fintype.sum_prod_type]
  rfl

end PG42

namespace PG42

open scoped Kronecker ComplexOrder

variable {d : Type} [Fintype d] [DecidableEq d]

lemma offset_exists (t ε : ℝ) (ht : 0 < t) (hε : 0 < ε) (s : ℝ) (hs : |s| ≤ t) :
    ∃ c : Fin ⌈t / ε⌉₊, |s - (-t + (2 * (c : ℝ) + 1) * ε)| ≤ ε := by
  have hJ : 0 < ⌈t / ε⌉₊ := Nat.ceil_pos.mpr (div_pos ht hε)
  have hJt : t ≤ (⌈t / ε⌉₊ : ℝ) * ε := by
    have := Nat.le_ceil (t / ε); rwa [div_le_iff₀ hε] at this
  rw [abs_le] at hs
  have hst : 0 ≤ (s + t) / (2 * ε) := div_nonneg (by linarith) (by positivity)
  have hc0l : (⌊(s + t) / (2 * ε)⌋₊ : ℝ) * (2 * ε) ≤ s + t := by
    have := Nat.floor_le hst; rwa [le_div_iff₀ (by positivity)] at this
  have hc0u : s + t < ((⌊(s + t) / (2 * ε)⌋₊ : ℝ) + 1) * (2 * ε) := by
    have := Nat.lt_floor_add_one ((s + t) / (2 * ε)); rwa [div_lt_iff₀ (by positivity)] at this
  refine ⟨⟨min ⌊(s + t) / (2 * ε)⌋₊ (⌈t / ε⌉₊ - 1), by omega⟩, ?_⟩
  simp only
  rw [abs_le]
  by_cases hc : ⌊(s + t) / (2 * ε)⌋₊ ≤ ⌈t / ε⌉₊ - 1
  · rw [min_eq_left hc]; constructor <;> nlinarith
  · push Not at hc
    rw [min_eq_right hc.le]
    have hcast : ((⌈t / ε⌉₊ - 1 : ℕ) : ℝ) = (⌈t / ε⌉₊ : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega)]; simp
    rw [hcast]
    have hge : (⌈t / ε⌉₊ : ℝ) ≤ ⌊(s + t) / (2 * ε)⌋₊ := by exact_mod_cast (show ⌈t / ε⌉₊ ≤ ⌊(s + t) / (2 * ε)⌋₊ by omega)
    constructor <;> nlinarith

lemma succ_x (O : Matrix d d ℂ) (hO : O.IsHermitian) (hOn : ‖O‖ ≤ 1) (ρ : Matrix d d ℂ)
    (hρ : WildeQIT.IsDensityOperator ρ) (n : ℕ) (hn : 1 ≤ n) (ε : ℝ) (hε : 0 < ε) :
    1 / (2 * (⌈Real.sqrt (2 / n) / ε⌉₊ : ℝ)) ≤
      ∑ zc : (Fin n → d) × Fin ⌈Real.sqrt (2 / n) / ε⌉₊,
        (if |(∑ j, hO.eigenvalues (zc.1 j)) / n +
            (-Real.sqrt (2 / n) + (2 * (zc.2 : ℝ) + 1) * ε) - obs O ρ| ≤ ε then
          ((measN (hO.eigenvectorUnitary : Matrix d d ℂ) n ⌈Real.sqrt (2 / n) / ε⌉₊ zc *
            tensorPow ρ n).trace).re else 0) := by
  obtain ⟨hq0, hq1, hqU, hμ⟩ := qd_props O hO ρ hρ
  have hnr : (0 : ℝ) < n := by exact_mod_cast hn
  have ht : 0 < Real.sqrt (2 / n) := Real.sqrt_pos.mpr (by positivity)
  have ht2 : Real.sqrt (2 / n) ^ 2 = 2 / n := Real.sq_sqrt (by positivity)
  have hJ : 0 < ⌈Real.sqrt (2 / n) / ε⌉₊ := Nat.ceil_pos.mpr (div_pos ht hε)
  have hJr : (0 : ℝ) < ⌈Real.sqrt (2 / n) / ε⌉₊ := by exact_mod_cast hJ
  -- the trace as a product law
  have htr : ∀ zc : (Fin n → d) × Fin ⌈Real.sqrt (2 / n) / ε⌉₊,
      ((measN (hO.eigenvectorUnitary : Matrix d d ℂ) n ⌈Real.sqrt (2 / n) / ε⌉₊ zc *
        tensorPow ρ n).trace).re =
        ((⌈Real.sqrt (2 / n) / ε⌉₊ : ℝ))⁻¹ * ∏ j, qd O hO ρ (zc.1 j) := by
    intro zc
    rw [measN_trace]
    simp only [hqU]
    rw [← Complex.ofReal_prod, ← Complex.ofReal_natCast, ← Complex.ofReal_inv, ← Complex.ofReal_mul,
      Complex.ofReal_re]
  simp only [htr]
  set J := ⌈Real.sqrt (2 / n) / ε⌉₊ with hJdef
  set t := Real.sqrt (2 / n) with htdef
  set μ := obs O ρ with hμdef
  set P : (Fin n → d) → ℝ := fun z => ∏ j, qd O hO ρ (z j) with hP
  set Abar : (Fin n → d) → ℝ := fun z => (∑ j, hO.eigenvalues (z j)) / n with hA
  have hP0 : ∀ z, 0 ≤ P z := fun z => Finset.prod_nonneg fun j _ => hq0 _
  -- step 1
  have step1 : ∑ z : Fin n → d, (if |Abar z - μ| ≤ t then (J : ℝ)⁻¹ * P z else 0) ≤
      ∑ zc : (Fin n → d) × Fin J, (if |(∑ j, hO.eigenvalues (zc.1 j)) / n +
          (-t + (2 * (zc.2 : ℝ) + 1) * ε) - μ| ≤ ε then (J : ℝ)⁻¹ * ∏ j, qd O hO ρ (zc.1 j) else 0) := by
    rw [Fintype.sum_prod_type]
    refine Finset.sum_le_sum fun z _ => ?_
    split_ifs with hz
    · obtain ⟨c, hc⟩ := offset_exists t ε ht hε (μ - Abar z) (by rwa [abs_sub_comm])
      have hgood : |(∑ j, hO.eigenvalues (z j)) / n + (-t + (2 * (c : ℝ) + 1) * ε) - μ| ≤ ε := by
        have : (∑ j, hO.eigenvalues (z j)) / n + (-t + (2 * (c : ℝ) + 1) * ε) - μ =
            -(μ - Abar z - (-t + (2 * (c : ℝ) + 1) * ε)) := by simp only [hA]; ring
        rw [this, abs_neg]; exact hc
      calc (J : ℝ)⁻¹ * P z = (if |(∑ j, hO.eigenvalues (z j)) / n + (-t + (2 * (c : ℝ) + 1) * ε) - μ| ≤ ε
            then (J : ℝ)⁻¹ * ∏ j, qd O hO ρ (z j) else 0) := by rw [if_pos hgood]
        _ ≤ _ := Finset.single_le_sum (f := fun c : Fin J => if |(∑ j, hO.eigenvalues (z j)) / n +
              (-t + (2 * (c : ℝ) + 1) * ε) - μ| ≤ ε then (J : ℝ)⁻¹ * ∏ j, qd O hO ρ (z j) else 0)
            (fun c _ => by split_ifs <;> [exact mul_nonneg (by positivity) (hP0 z); exact le_rfl])
            (Finset.mem_univ c)
    · exact Finset.sum_nonneg fun c _ => by
        split_ifs <;> [exact mul_nonneg (by positivity) (hP0 z); exact le_rfl]
  -- step 2: Chebyshev
  have hvar : E (qd O hO ρ) (fun v : Fin n → d => ((∑ b, hO.eigenvalues (v b)) / n -
      ∑ x, qd O hO ρ x * hO.eigenvalues x) ^ 2) ≤ 1 / n := by
    rw [E_var (qd O hO ρ) hq1 hn hO.eigenvalues]
    apply div_le_div_of_nonneg_right _ hnr.le
    set μ' := ∑ x, qd O hO ρ x * hO.eigenvalues x
    have e : ∑ x, qd O hO ρ x * (hO.eigenvalues x - μ') ^ 2 =
        ∑ x, qd O hO ρ x * hO.eigenvalues x ^ 2 - μ' ^ 2 := by
      have : ∀ x, qd O hO ρ x * (hO.eigenvalues x - μ') ^ 2 = qd O hO ρ x * hO.eigenvalues x ^ 2 -
          2 * μ' * (qd O hO ρ x * hO.eigenvalues x) + μ' ^ 2 * qd O hO ρ x := by intro x; ring
      simp only [this, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hq1]
      ring
    rw [e]
    have : ∑ x, qd O hO ρ x * hO.eigenvalues x ^ 2 ≤ ∑ x, qd O hO ρ x := by
      refine Finset.sum_le_sum fun x _ => ?_
      have h1 := eig_bound O hO hOn x
      have : hO.eigenvalues x ^ 2 ≤ 1 := by
        rw [← sq_abs]; nlinarith [abs_nonneg (hO.eigenvalues x)]
      nlinarith [hq0 x]
    nlinarith [sq_nonneg μ']
  have hμ' : ∑ x, qd O hO ρ x * hO.eigenvalues x = μ := by
    rw [hμ]; exact Finset.sum_congr rfl fun x _ => mul_comm _ _
  rw [hμ'] at hvar
  have hcheb : ∀ z, (if |Abar z - μ| ≤ t then (0 : ℝ) else 1) ≤ (Abar z - μ) ^ 2 / t ^ 2 := by
    intro z
    split_ifs with hz
    · positivity
    · push Not at hz
      rw [le_div_iff₀ (by positivity), one_mul, ← sq_abs (Abar z - μ)]
      exact pow_le_pow_left₀ ht.le hz.le 2
  have hbad : ∑ z : Fin n → d, P z * (if |Abar z - μ| ≤ t then (0 : ℝ) else 1) ≤ 1 / 2 := by
    calc ∑ z : Fin n → d, P z * (if |Abar z - μ| ≤ t then (0 : ℝ) else 1)
        ≤ ∑ z : Fin n → d, P z * ((Abar z - μ) ^ 2 / t ^ 2) :=
          Finset.sum_le_sum fun z _ => mul_le_mul_of_nonneg_left (hcheb z) (hP0 z)
      _ = E (qd O hO ρ) (fun v : Fin n → d => ((∑ b, hO.eigenvalues (v b)) / n - μ) ^ 2) / t ^ 2 := by
          unfold E
          rw [Finset.sum_div]
          refine Finset.sum_congr rfl fun z _ => ?_
          simp only [hP, hA]
          ring
      _ ≤ (1 / n) / (2 / n) := by
          rw [ht2]; exact div_le_div_of_nonneg_right hvar (by positivity)
      _ = 1 / 2 := by field_simp
  have htot : ∑ z : Fin n → d, P z = 1 := by
    have := E_one (qd O hO ρ) hq1 (n := n)
    unfold E at this
    simpa [hP] using this
  have hgood : 1 / 2 ≤ ∑ z : Fin n → d, (if |Abar z - μ| ≤ t then P z else 0) := by
    have hsplit : ∀ z, P z = (if |Abar z - μ| ≤ t then P z else 0) +
        P z * (if |Abar z - μ| ≤ t then (0 : ℝ) else 1) := by
      intro z; split_ifs <;> ring
    have : ∑ z : Fin n → d, P z = ∑ z : Fin n → d, (if |Abar z - μ| ≤ t then P z else 0) +
        ∑ z : Fin n → d, P z * (if |Abar z - μ| ≤ t then (0 : ℝ) else 1) := by
      rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun z _ => hsplit z
    linarith
  calc 1 / (2 * (J : ℝ)) = (J : ℝ)⁻¹ * (1 / 2) := by field_simp
    _ ≤ (J : ℝ)⁻¹ * ∑ z : Fin n → d, (if |Abar z - μ| ≤ t then P z else 0) := by gcongr
    _ = ∑ z : Fin n → d, (if |Abar z - μ| ≤ t then (J : ℝ)⁻¹ * P z else 0) := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun z _ => by split_ifs <;> ring
    _ ≤ _ := step1

end PG42

namespace PG42

open scoped Kronecker ComplexOrder

lemma final_ineq (n : ℕ) (hn1 : 1 ≤ n) (ε δ : ℝ) (hε : 0 < ε) (hδ : 1 / 2 < δ) (hδ1 : δ < 1)
    (hn : 2000000 * Real.log 2 * Real.log (1 / δ) / ε ^ 2 ≤ n) :
    1 - δ ≤ 1 / (2 * (⌈Real.sqrt (2 / n) / ε⌉₊ : ℝ)) := by
  have hl2 : (1 / 2 : ℝ) < Real.log 2 := by have := Real.log_two_gt_d9; linarith
  have hδ0 : 0 < δ := by linarith
  have hlog : 1 - δ ≤ Real.log (1 / δ) := by
    rw [one_div, Real.log_inv]; have := Real.log_le_sub_one_of_pos hδ0; linarith
  have hnr : (0 : ℝ) < n := by exact_mod_cast hn1
  have hC : (0 : ℝ) < 2000000 * Real.log 2 := by positivity
  have h1 : (1 - δ) * (2000000 * Real.log 2) ≤ n * ε ^ 2 := by
    rw [div_le_iff₀ (by positivity)] at hn
    nlinarith
  have ht : 0 < Real.sqrt (2 / n) := Real.sqrt_pos.mpr (by positivity)
  have ht2 : Real.sqrt (2 / n) ^ 2 = 2 / n := Real.sq_sqrt (by positivity)
  have hJ1 : 1 ≤ ⌈Real.sqrt (2 / n) / ε⌉₊ :=
    Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr (div_pos ht hε)).ne'
  have hJlt : (⌈Real.sqrt (2 / n) / ε⌉₊ : ℝ) < Real.sqrt (2 / n) / ε + 1 :=
    Nat.ceil_lt_add_one (div_pos ht hε).le
  rcases Nat.lt_or_ge ⌈Real.sqrt (2 / n) / ε⌉₊ 2 with hJ2 | hJ2
  · have : ⌈Real.sqrt (2 / n) / ε⌉₊ = 1 := by omega
    rw [this]; push_cast; linarith
  · have hJ2r : (2 : ℝ) ≤ ⌈Real.sqrt (2 / n) / ε⌉₊ := by exact_mod_cast hJ2
    have hgt1 : 1 < Real.sqrt (2 / n) / ε := by linarith
    have htε : ε < Real.sqrt (2 / n) := by rwa [lt_div_iff₀ hε, one_mul] at hgt1
    have hJb : (⌈Real.sqrt (2 / n) / ε⌉₊ : ℝ) * ε < 2 * Real.sqrt (2 / n) := by
      have : (⌈Real.sqrt (2 / n) / ε⌉₊ : ℝ) < 2 * (Real.sqrt (2 / n) / ε) := by linarith
      rw [mul_div_assoc'] at this
      rwa [lt_div_iff₀ hε] at this
    have hne2 : n * ε ^ 2 < 2 := by
      have h3 : ε ^ 2 < Real.sqrt (2 / n) ^ 2 := by nlinarith
      rw [ht2, lt_div_iff₀ hnr, mul_comm] at h3
      exact h3
    have htne : Real.sqrt (2 / n) * n * ε < 2 := by
      have hsq : (Real.sqrt (2 / n) * n * ε) ^ 2 = 2 * (n * ε ^ 2) := by
        rw [mul_pow, mul_pow, ht2]; field_simp
      have h4 : (Real.sqrt (2 / n) * n * ε) ^ 2 < 2 ^ 2 := by rw [hsq]; nlinarith
      have h0 : 0 ≤ Real.sqrt (2 / n) * n * ε := by positivity
      nlinarith [sq_nonneg (Real.sqrt (2 / n) * n * ε - 2)]
    have hstep : (1 - δ) * (4 * Real.sqrt (2 / n)) ≤ ε := by
      have h2 : (1 - δ) * (4 * Real.sqrt (2 / n)) * (2000000 * Real.log 2) ≤
          n * ε ^ 2 * (4 * Real.sqrt (2 / n)) := by nlinarith
      have h3 : n * ε ^ 2 * (4 * Real.sqrt (2 / n)) ≤ ε * (2000000 * Real.log 2) := by
        have : n * ε ^ 2 * (4 * Real.sqrt (2 / n)) = ε * (4 * (Real.sqrt (2 / n) * n * ε)) := by ring
        rw [this]
        apply mul_le_mul_of_nonneg_left _ hε.le
        nlinarith
      have h5 : (1 - δ) * (4 * Real.sqrt (2 / n)) * (2000000 * Real.log 2) ≤
          ε * (2000000 * Real.log 2) := h2.trans h3
      exact le_of_mul_le_mul_right h5 hC
    rw [le_div_iff₀ (by positivity)]
    nlinarith

end PG42

namespace PG42

open scoped Kronecker ComplexOrder

lemma partC3 {L d : Type} [Fintype L] [Fintype d] [DecidableEq d] (ρ : L → Matrix d d ℂ)
    (hρ : ∀ x, WildeQIT.IsDensityOperator (ρ x)) (p : L → ℝ) (hp0 : ∀ x, 0 ≤ p x)
    (hp1 : ∑ x, p x = 1) (O : Fin 1 → Matrix d d ℂ) (hOh : ∀ i, (O i).IsHermitian)
    (hOn : ∀ i, ‖O i‖ ≤ 1) (ε δ : ℝ) (hε : 0 < ε) (hδ : 1 / 2 < δ) (hδ1 : δ < 1) (n : ℕ)
    (hn : 2000000 * Real.log 2 * Real.log (1 / δ) / ε ^ 2 ≤ n) :
    ∃ (Z : Type) (_ : Fintype Z) (N : Z → Matrix (Fin n → d) (Fin n → d) ℂ)
      (g : Z → Fin 1 → ℝ), QAlgorithms.IsPOVM N ∧
      1 - δ ≤ ∑ x, p x * ∑ z with (∀ i, |g z i - obs (O i) (ρ x)| ≤ ε),
        (N z * tensorPow (ρ x) n).trace.re := by
  have hl2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hlogδ : 0 < Real.log (1 / δ) := Real.log_pos (by rw [lt_div_iff₀ (by linarith)]; linarith)
  have hn1 : 1 ≤ n := by
    have : (0 : ℝ) < n := lt_of_lt_of_le (by positivity) hn
    exact Nat.one_le_iff_ne_zero.mpr (by exact_mod_cast this.ne')
  have hnr : (0 : ℝ) < n := by exact_mod_cast hn1
  have hJ : 0 < ⌈Real.sqrt (2 / n) / ε⌉₊ :=
    Nat.ceil_pos.mpr (div_pos (Real.sqrt_pos.mpr (by positivity)) hε)
  have hUU : ((hOh 0).eigenvectorUnitary : Matrix d d ℂ) *
      star ((hOh 0).eigenvectorUnitary : Matrix d d ℂ) = 1 :=
    Matrix.mem_unitaryGroup_iff.mp (hOh 0).eigenvectorUnitary.2
  refine ⟨(Fin n → d) × Fin ⌈Real.sqrt (2 / n) / ε⌉₊, inferInstance,
    measN ((hOh 0).eigenvectorUnitary : Matrix d d ℂ) n ⌈Real.sqrt (2 / n) / ε⌉₊,
    fun zc _ => (∑ j, (hOh 0).eigenvalues (zc.1 j)) / n +
      (-Real.sqrt (2 / n) + (2 * (zc.2 : ℝ) + 1) * ε),
    measN_povm _ hUU n _ hJ, ?_⟩
  calc 1 - δ ≤ 1 / (2 * (⌈Real.sqrt (2 / n) / ε⌉₊ : ℝ)) := final_ineq n hn1 ε δ hε hδ hδ1 hn
    _ = ∑ x, p x * (1 / (2 * (⌈Real.sqrt (2 / n) / ε⌉₊ : ℝ))) := by
        rw [← Finset.sum_mul, hp1, one_mul]
    _ ≤ _ := by
        refine Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left ?_ (hp0 x)
        rw [Finset.sum_filter]
        simp only [Fin.forall_fin_one]
        exact succ_x (O 0) (hOh 0) (hOn 0) (ρ x) (hρ x) n hn1 ε hε

lemma obs_bound {d : Type} [Fintype d] [DecidableEq d] (O ρ : Matrix d d ℂ) (hO : O.IsHermitian)
    (hOn : ‖O‖ ≤ 1) (hρ : WildeQIT.IsDensityOperator ρ) : |obs O ρ| ≤ 1 := by
  obtain ⟨hq0, hq1, _, hμ⟩ := qd_props O hO ρ hρ
  rw [hμ]
  calc |∑ e, hO.eigenvalues e * qd O hO ρ e| ≤ ∑ e, |hO.eigenvalues e * qd O hO ρ e| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ e, qd O hO ρ e := by
        refine Finset.sum_le_sum fun e _ => ?_
        rw [abs_mul, abs_of_nonneg (hq0 e)]
        have := eig_bound O hO hOn e
        nlinarith [hq0 e]
    _ = 1 := hq1

lemma trivial_povm {d : Type} [Fintype d] [DecidableEq d] (n : ℕ) :
    QAlgorithms.IsPOVM (fun _ : Unit => (1 : Matrix (Fin n → d) (Fin n → d) ℂ)) :=
  ⟨fun _ => Matrix.PosSemidef.one, by simp⟩

lemma trivial_nonneg {L d : Type} [Fintype L] [Fintype d] [DecidableEq d] {m : ℕ}
    (ρ : L → Matrix d d ℂ) (hρ : ∀ x, WildeQIT.IsDensityOperator (ρ x)) (p : L → ℝ)
    (hp0 : ∀ x, 0 ≤ p x) (O : Fin m → Matrix d d ℂ) (ε : ℝ) (n : ℕ) :
    0 ≤ ∑ x, p x * ∑ z ∈ Finset.univ.filter
        (fun z : Unit => ∀ i, |(fun (_ : Unit) (_ : Fin m) => (0 : ℝ)) z i - obs (O i) (ρ x)| ≤ ε),
        ((1 : Matrix (Fin n → d) (Fin n → d) ℂ) * tensorPow (ρ x) n).trace.re := by
  refine Finset.sum_nonneg fun x _ => mul_nonneg (hp0 x) (Finset.sum_nonneg fun z _ => ?_)
  rw [Matrix.one_mul, tensorPow_trace (ρ x) (hρ x).2, Complex.one_re]
  norm_num

end PG42

theorem solution :
    ∃ C : ℝ, 0 < C ∧
      (∀ (m : ℕ) (ε δ : ℝ), 1 ≤ m → 0 < ε → ε ≤ 2 → 0 < δ → δ < 1 →
        ∃ k T R : ℕ, Admissible m ε δ k T R ∧
          ((R * (k * (2 * T - 1)) : ℕ) : ℝ) ≤
            C * Real.log (2 * (m : ℝ)) * Real.log (2 * (m : ℝ) / δ) / ε ^ 2) ∧
      (∀ {L d : Type} [Fintype L] [Fintype d] [DecidableEq d] (ρ : L → Matrix d d ℂ),
        (∀ x, WildeQIT.IsDensityOperator (ρ x)) →
        ∀ p : L → ℝ, (∀ x, 0 ≤ p x) → ∑ x, p x = 1 →
        ∀ (m : ℕ), 1 ≤ m → ∀ O : Fin m → Matrix d d ℂ, (∀ i, (O i).IsHermitian) →
        (∀ i, ‖O i‖ ≤ 1) → ∀ ε δ : ℝ, 0 < ε → 0 < δ →
          (∀ k T R : ℕ, Admissible m ε δ k T R → failureProb p ρ O ε k T R ≤ δ) ∧
          (∀ n : ℕ, C * Real.log (2 * (m : ℝ)) * Real.log ((m : ℝ) / δ) / ε ^ 2 ≤ (n : ℝ) →
            ∃ (Z : Type) (_ : Fintype Z) (N : Z → Matrix (Fin n → d) (Fin n → d) ℂ)
              (g : Z → Fin m → ℝ), QAlgorithms.IsPOVM N ∧
              1 - δ ≤ ∑ x, p x * ∑ z with (∀ i, |g z i - obs (O i) (ρ x)| ≤ ε),
                (N z * tensorPow (ρ x) n).trace.re)) := by
  refine ⟨2000000, by norm_num, ?_, ?_⟩
  · intro m ε δ hm hε hε2 hδ hδ1
    obtain ⟨k, T, R, hA, hb⟩ := PG42.params m hm ε δ hε hε2 hδ hδ1
    refine ⟨k, T, R, hA, hb.trans ?_⟩
    have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
    have hL1 : 0 ≤ Real.log (2 * (m : ℝ)) := Real.log_nonneg (by linarith)
    have hL2 : 0 ≤ Real.log (2 * (m : ℝ) / δ) :=
      Real.log_nonneg (by rw [le_div_iff₀ hδ]; nlinarith)
    have hX : 0 ≤ Real.log (2 * (m : ℝ)) * Real.log (2 * (m : ℝ) / δ) / ε ^ 2 := by positivity
    have e1 : 746928 * Real.log (2 * (m : ℝ)) * Real.log (2 * (m : ℝ) / δ) / ε ^ 2 =
        746928 * (Real.log (2 * (m : ℝ)) * Real.log (2 * (m : ℝ) / δ) / ε ^ 2) := by ring
    have e2 : 2000000 * Real.log (2 * (m : ℝ)) * Real.log (2 * (m : ℝ) / δ) / ε ^ 2 =
        2000000 * (Real.log (2 * (m : ℝ)) * Real.log (2 * (m : ℝ) / δ) / ε ^ 2) := by ring
    rw [e1, e2]
    nlinarith
  · intro L d _ _ _ ρ hρ p hp0 hp1 m hm O hOh hOn ε δ hε hδ
    refine ⟨fun k T R hA => PG42.partA ρ hρ p hp0 hp1 m hm O hOh hOn ε δ hε k T R hA, ?_⟩
    intro n hn
    by_cases hδ1 : 1 ≤ δ
    · refine ⟨Unit, inferInstance, fun _ => 1, fun _ _ => 0, PG42.trivial_povm n, ?_⟩
      have := PG42.trivial_nonneg ρ hρ p hp0 O ε n
      linarith
    by_cases hε2 : 2 < ε
    · refine ⟨Unit, inferInstance, fun _ => 1, fun _ _ => 0, PG42.trivial_povm n, ?_⟩
      have hall : ∀ x, (∑ z ∈ Finset.univ.filter (fun z : Unit => ∀ i,
          |(fun (_ : Unit) (_ : Fin m) => (0 : ℝ)) z i - obs (O i) (ρ x)| ≤ ε),
          ((1 : Matrix (Fin n → d) (Fin n → d) ℂ) * tensorPow (ρ x) n).trace.re) = 1 := by
        intro x
        rw [Finset.filter_true_of_mem]
        · simp [Matrix.one_mul, PG42.tensorPow_trace (ρ x) (hρ x).2]
        · intro z _ i
          have := PG42.obs_bound (O i) (ρ x) (hOh i) (hOn i) (hρ x)
          simp only [zero_sub, abs_neg]
          linarith
      simp only [hall, mul_one, hp1]
      linarith
    push Not at hδ1 hε2
    by_cases hmδ : 2 ≤ (m : ℝ) / δ
    · obtain ⟨k, T, R, hA, hb⟩ := PG42.params m hm ε δ hε hε2 hδ hδ1
      apply PG42.partC2 ρ hρ p hp0 hp1 m hm O hOh hOn ε δ hε k T R hA n
      have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
      have hL1 : 0 ≤ Real.log (2 * (m : ℝ)) := Real.log_nonneg (by linarith)
      have hl2 : Real.log 2 ≤ Real.log ((m : ℝ) / δ) := Real.log_le_log (by norm_num) hmδ
      have hlm : 0 ≤ Real.log ((m : ℝ) / δ) := le_trans (Real.log_nonneg (by norm_num)) hl2
      have hL2 : Real.log (2 * (m : ℝ) / δ) ≤ 2 * Real.log ((m : ℝ) / δ) := by
        rw [mul_div_assoc, Real.log_mul (by norm_num) (by positivity)]
        linarith
      have hchain : ((R * (k * (2 * T - 1)) : ℕ) : ℝ) ≤ n := by
        calc ((R * (k * (2 * T - 1)) : ℕ) : ℝ)
            ≤ 746928 * Real.log (2 * (m : ℝ)) * Real.log (2 * (m : ℝ) / δ) / ε ^ 2 := hb
          _ ≤ 2000000 * Real.log (2 * (m : ℝ)) * Real.log ((m : ℝ) / δ) / ε ^ 2 := by
              apply div_le_div_of_nonneg_right _ (by positivity)
              have : Real.log (2 * (m : ℝ)) * Real.log (2 * (m : ℝ) / δ) ≤
                  Real.log (2 * (m : ℝ)) * (2 * Real.log ((m : ℝ) / δ)) :=
                mul_le_mul_of_nonneg_left hL2 hL1
              nlinarith [mul_nonneg hL1 hlm]
          _ ≤ n := hn
      exact_mod_cast hchain
    · push Not at hmδ
      have hm2 : m = 1 := by
        have h1 : (m : ℝ) < 2 * δ := by rwa [div_lt_iff₀ hδ] at hmδ
        have h2 : (m : ℝ) < 2 := by linarith
        have h3 : m < 2 := by exact_mod_cast h2
        omega
      subst hm2
      have hδ2 : 1 / 2 < δ := by
        have : (1 : ℝ) < 2 * δ := by
          have := hmδ; rw [Nat.cast_one, div_lt_iff₀ hδ] at this; linarith
        linarith
      have hn' : 2000000 * Real.log 2 * Real.log (1 / δ) / ε ^ 2 ≤ n := by
        simpa using hn
      exact PG42.partC3 ρ hρ p hp0 hp1 O hOh hOn ε δ hε hδ2 hδ1 n hn'
