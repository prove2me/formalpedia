-- Prove2me | solution 1 for GaspariniIacopetta2026.theorem_1_tight
-- status  : ACCEPTED   (prove)
-- author  : @Meshaal Alenezi
-- created : 2026-12-14T01:04:17.600663+00:00
-- url     : https://prove2.me/submissions/3f8b71ab-a2fd-4ebd-898e-4b191205e924

import Definitions.hex_5b.hex_07.Def_GaspariniIacopetta2026_Defs
import Mathlib
set_option autoImplicit false

set_option autoImplicit false

namespace GaspariniIacopetta2026

open Finset

/-! ## Lemma 1: conditioning on success (classical form) -/

theorem tv_comm {ι : Type*} [Fintype ι] (P Q : ι → ℝ) : tv P Q = tv Q P := by
  unfold tv
  congr 1
  exact Finset.sum_congr rfl (fun x _ => abs_sub_comm _ _)

theorem tv_nonneg {ι : Type*} [Fintype ι] (P Q : ι → ℝ) : 0 ≤ tv P Q := by
  unfold tv
  have : 0 ≤ ∑ x, |P x - Q x| := Finset.sum_nonneg (fun x _ => abs_nonneg _)
  linarith

theorem tv_le_one {ι : Type*} [Fintype ι] {P Q : ι → ℝ} (hP : IsDist P) (hQ : IsDist Q) :
    tv P Q ≤ 1 := by
  unfold tv
  have h : ∑ x, |P x - Q x| ≤ ∑ x, (P x + Q x) := by
    apply Finset.sum_le_sum
    intro x _
    have := hP.1 x
    have := hQ.1 x
    rw [abs_le]
    constructor <;> linarith
  rw [Finset.sum_add_distrib, hP.2, hQ.2] at h
  linarith

/-- Contractivity of a substochastic map, keeping track of the lost (failure) weight. -/
theorem contract_substochastic {ι κ : Type*} [Fintype ι] [Fintype κ] {P Q : ι → ℝ}
    (hP : IsDist P) (hQ : IsDist Q) {S : ι → κ → ℝ} (hS : IsSubstochastic S) :
    ∑ y, |applyMap S P y - applyMap S Q y|
      + |∑ y, applyMap S P y - ∑ y, applyMap S Q y| ≤ 2 * tv P Q := by
  unfold applyMap tv
  set s : ι → ℝ := fun x => ∑ y, S x y with hs
  have h1 : ∑ y, |∑ x, P x * S x y - ∑ x, Q x * S x y| ≤ ∑ x, |P x - Q x| * s x := by
    calc ∑ y, |∑ x, P x * S x y - ∑ x, Q x * S x y|
        = ∑ y, |∑ x, (P x - Q x) * S x y| := by
          apply Finset.sum_congr rfl
          intro y _
          rw [← Finset.sum_sub_distrib]
          congr 1
          exact Finset.sum_congr rfl (fun x _ => by ring)
      _ ≤ ∑ y, ∑ x, |P x - Q x| * S x y := by
          apply Finset.sum_le_sum
          intro y _
          refine (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq ?_)
          apply Finset.sum_congr rfl
          intro x _
          rw [abs_mul, abs_of_nonneg (hS.1 x y)]
      _ = ∑ x, |P x - Q x| * s x := by
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl
          intro x _
          rw [hs, Finset.mul_sum]
  have hsum0 : ∑ x, (P x - Q x) = 0 := by
    rw [Finset.sum_sub_distrib, hP.2, hQ.2]; ring
  have h2 : |∑ y, ∑ x, P x * S x y - ∑ y, ∑ x, Q x * S x y|
      ≤ ∑ x, |P x - Q x| * (1 - s x) := by
    have e : ∑ y, ∑ x, P x * S x y - ∑ y, ∑ x, Q x * S x y
        = -∑ x, (P x - Q x) * (1 - s x) := by
      rw [Finset.sum_comm, Finset.sum_comm (f := fun y x => Q x * S x y)]
      have : ∑ x, (P x - Q x) * (1 - s x) = ∑ x, (P x - Q x) - ∑ x, (P x - Q x) * s x := by
        rw [← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl (fun x _ => by ring)
      rw [this, hsum0, zero_sub, neg_neg, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro x _
      simp only [hs, Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl (fun y _ => by ring)
    rw [e, abs_neg]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq ?_)
    apply Finset.sum_congr rfl
    intro x _
    have : 0 ≤ 1 - s x := by have := hS.2 x; rw [hs]; linarith
    rw [abs_mul, abs_of_nonneg this]
  have h3 : ∑ x, |P x - Q x| * s x + ∑ x, |P x - Q x| * (1 - s x) = ∑ x, |P x - Q x| := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun x _ => by ring)
  linarith

/-- Normalizing two nonnegative vectors: `‖A/a - B/b‖₁ · a ≤ ‖A - B‖₁ + |a - b|`. -/
theorem normalize_bound {κ : Type*} [Fintype κ] (A B : κ → ℝ) (hB : ∀ y, 0 ≤ B y)
    (ha : 0 < ∑ y, A y) (hb : 0 < ∑ y, B y) :
    (∑ y, A y) * ∑ y, |A y / (∑ y, A y) - B y / (∑ y, B y)|
      ≤ ∑ y, |A y - B y| + |∑ y, A y - ∑ y, B y| := by
  set a := ∑ y, A y with ha_def
  set b := ∑ y, B y with hb_def
  rw [Finset.mul_sum]
  have key : ∀ y, a * |A y / a - B y / b| ≤ |A y - B y| + B y * |a - b| / b := by
    intro y
    have e : a * (A y / a - B y / b) = (A y - B y) + B y * (b - a) / b := by
      field_simp
      ring
    rw [← abs_of_pos ha, ← abs_mul, abs_of_pos ha, e]
    refine (abs_add_le _ _).trans ?_
    rw [abs_div, abs_mul, abs_of_nonneg (hB y), abs_of_pos hb, abs_sub_comm b a]
  calc ∑ y, a * |A y / a - B y / b|
      ≤ ∑ y, (|A y - B y| + B y * |a - b| / b) := Finset.sum_le_sum (fun y _ => key y)
    _ = ∑ y, |A y - B y| + |a - b| := by
      rw [Finset.sum_add_distrib]
      congr 1
      rw [← Finset.sum_div, ← Finset.sum_mul, ← hb_def]
      field_simp

/-- **Lemma 1** (classical form). Two distributions at total variation distance `δ`, a
substochastic success map with success probabilities `q, q̃ > 0`: the normalized outputs
are within `min 1 (δ / max q q̃)`. -/
theorem lemma_1 {ι κ : Type*} [Fintype ι] [Fintype κ] {P Q : ι → ℝ}
    (hP : IsDist P) (hQ : IsDist Q) {S : ι → κ → ℝ} (hS : IsSubstochastic S)
    (hq : 0 < ∑ y, applyMap S P y) (hq' : 0 < ∑ y, applyMap S Q y) :
    tv (fun y => applyMap S P y / ∑ y, applyMap S P y)
        (fun y => applyMap S Q y / ∑ y, applyMap S Q y)
      ≤ min 1 (tv P Q / max (∑ y, applyMap S P y) (∑ y, applyMap S Q y)) := by
  set A := applyMap S P with hA
  set B := applyMap S Q with hB
  have hA0 : ∀ y, 0 ≤ A y := fun y =>
    Finset.sum_nonneg (fun x _ => mul_nonneg (hP.1 x) (hS.1 x y))
  have hB0 : ∀ y, 0 ≤ B y := fun y =>
    Finset.sum_nonneg (fun x _ => mul_nonneg (hQ.1 x) (hS.1 x y))
  have hc := contract_substochastic hP hQ hS
  rw [← hA, ← hB] at hc
  have n1 := normalize_bound A B hB0 hq hq'
  have n2 := normalize_bound B A hA0 hq' hq
  have hsym1 : ∑ y, |B y - A y| = ∑ y, |A y - B y| :=
    Finset.sum_congr rfl (fun y _ => abs_sub_comm _ _)
  have hsym2 : ∑ y, |B y / (∑ y, B y) - A y / (∑ y, A y)|
      = ∑ y, |A y / (∑ y, A y) - B y / (∑ y, B y)| :=
    Finset.sum_congr rfl (fun y _ => abs_sub_comm _ _)
  rw [hsym1, hsym2, abs_sub_comm] at n2
  set D := ∑ y, |A y / (∑ y, A y) - B y / (∑ y, B y)| with hD
  have hdist : IsDist (fun y => A y / ∑ y, A y) := by
    refine ⟨fun y => div_nonneg (hA0 y) hq.le, ?_⟩
    rw [← Finset.sum_div, div_self hq.ne']
  have hdist' : IsDist (fun y => B y / ∑ y, B y) := by
    refine ⟨fun y => div_nonneg (hB0 y) hq'.le, ?_⟩
    rw [← Finset.sum_div, div_self hq'.ne']
  refine le_min (tv_le_one hdist hdist') ?_
  unfold tv at hc ⊢
  rw [← hD, le_div_iff₀ (lt_max_of_lt_left hq)]
  rcases le_total (∑ y, A y) (∑ y, B y) with h | h
  · rw [max_eq_right h]; nlinarith
  · rw [max_eq_left h]; nlinarith

/-- Lemma 1 for outcomes `some c` (conclusions) and `none` (heralded failure). -/
theorem lemma_1_heralded {C : Type*} [Fintype C] {P Q : Option C → ℝ}
    (hP : IsDist P) (hQ : IsDist Q) (hq : 0 < succ P) (hq' : 0 < succ Q) :
    tv (condSucc P) (condSucc Q) ≤ min 1 (tv P Q / max (succ P) (succ Q)) := by
  classical
  let S : Option C → C → ℝ := fun o c => if o = some c then 1 else 0
  have hS : IsSubstochastic S := by
    refine ⟨fun o c => by simp only [S]; split_ifs <;> norm_num, fun o => ?_⟩
    cases o with
    | none => simp [S]
    | some c => simp [S]
  have hmap : ∀ R : Option C → ℝ, applyMap S R = fun c => R (some c) := by
    intro R
    funext c
    simp [applyMap, S]
  have h := lemma_1 hP hQ hS (by rw [hmap]; exact hq) (by rw [hmap]; exact hq')
  simp only [hmap] at h
  exact h

/-! ## Tightness of Lemma 1 and the number of attempts -/

/-- The three-outcome example of the proof of Lemma 1 attains the bound. -/
theorem lemma_1_tight (q δ : ℝ) (hδ : 0 < δ) (hδq : δ ≤ q) (hq1 : q ≤ 1) :
    let P : Option (Fin 2) → ℝ := fun o => Option.elim o (1 - q) ![q, 0]
    let Q : Option (Fin 2) → ℝ := fun o => Option.elim o (1 - q) ![q - δ, δ]
    IsDist P ∧ IsDist Q ∧ tv P Q = δ ∧ succ P = q ∧ succ Q = q ∧
      tv (condSucc P) (condSucc Q) = min 1 (tv P Q / max (succ P) (succ Q)) := by
  intro P Q
  have hq : 0 < q := lt_of_lt_of_le hδ hδq
  have sP : succ P = q := by simp [succ, P, Fin.sum_univ_two]
  have sQ : succ Q = q := by simp [succ, Q, Fin.sum_univ_two]
  have tPQ : tv P Q = δ := by
    simp only [tv, Fintype.sum_option, Fin.sum_univ_two, P, Q, Option.elim]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, sub_self, abs_zero]
    rw [show q - (q - δ) = δ by ring, abs_of_pos hδ, zero_sub, abs_neg, abs_of_pos hδ]
    ring
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, tPQ, sP, sQ, ?_⟩
  · intro o
    cases o with
    | none => simp [P]; linarith
    | some i => fin_cases i <;> simp [P]; linarith
  · simp [P, Fintype.sum_option, Fin.sum_univ_two]
  · intro o
    cases o with
    | none => simp [Q]; linarith
    | some i => fin_cases i <;> simp [Q] <;> linarith
  · simp [Q, Fintype.sum_option, Fin.sum_univ_two]
  · rw [tPQ, sP, sQ, max_self, min_eq_right ((div_le_one hq).2 hδq)]
    simp only [tv, condSucc]
    rw [sP, sQ]
    simp only [Fin.sum_univ_two, P, Q, Option.elim, Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [div_self hq.ne', zero_div, show 1 - (q - δ) / q = δ / q by field_simp; ring,
      zero_sub, abs_neg, abs_of_pos (div_pos hδ hq)]
    ring

/-- An outcome distribution within `η` of one that succeeds with probability `q`
succeeds with probability at least `q - η`. -/
theorem succ_ge_of_tv {C : Type*} [Fintype C] {P Q : Option C → ℝ}
    (hP : IsDist P) (hQ : IsDist Q) {η : ℝ} (h : tv P Q ≤ η) : succ P - η ≤ succ Q := by
  have tot : ∀ R : Option C → ℝ, IsDist R → R none + succ R = 1 := by
    intro R hR
    rw [← hR.2, Fintype.sum_option, succ]
  have e1 : succ P - succ Q = ∑ c, (P (some c) - Q (some c)) := by
    rw [succ, succ, Finset.sum_sub_distrib]
  have e2 : succ P - succ Q ≤ ∑ c, |P (some c) - Q (some c)| := by
    rw [e1]
    exact Finset.sum_le_sum (fun c _ => le_abs_self _)
  have e3 : succ P - succ Q ≤ |P none - Q none| := by
    have := tot P hP
    have := tot Q hQ
    have : succ P - succ Q = -(P none - Q none) := by linarith
    rw [this]
    exact neg_le_abs _
  unfold tv at h
  rw [Fintype.sum_option] at h
  linarith

theorem succ_le_one {C : Type*} [Fintype C] {P : Option C → ℝ} (hP : IsDist P) :
    succ P ≤ 1 := by
  have := hP.2
  rw [Fintype.sum_option] at this
  have := hP.1 none
  rw [succ]
  linarith

/-- If every attempt (given any history of earlier failures) succeeds with probability at
least `p > 0`, the tail sum `∑_j P(N > j)` converges and is at most `1/p`. -/
theorem attempts_bound (s : ℕ → ℝ) (p : ℝ) (hp : 0 < p) (hs : ∀ i, p ≤ s i ∧ s i ≤ 1) :
    Summable (fun j => ∏ i ∈ Finset.range j, (1 - s i)) ∧ expectedAttempts s ≤ 1 / p := by
  have hp1 : p ≤ 1 := (hs 0).1.trans (hs 0).2
  have h0 : ∀ j, 0 ≤ ∏ i ∈ Finset.range j, (1 - s i) := fun j =>
    Finset.prod_nonneg (fun i _ => by linarith [(hs i).2])
  have hle : ∀ j, ∏ i ∈ Finset.range j, (1 - s i) ≤ (1 - p) ^ j := by
    intro j
    calc ∏ i ∈ Finset.range j, (1 - s i) ≤ ∏ _i ∈ Finset.range j, (1 - p) :=
          Finset.prod_le_prod (fun i _ => by linarith [(hs i).2])
            (fun i _ => by linarith [(hs i).1])
      _ = (1 - p) ^ j := by rw [Finset.prod_const, Finset.card_range]
  have hg : Summable (fun j : ℕ => (1 - p) ^ j) :=
    summable_geometric_of_lt_one (by linarith) (by linarith)
  have hsum : Summable (fun j => ∏ i ∈ Finset.range j, (1 - s i)) :=
    Summable.of_nonneg_of_le h0 hle hg
  refine ⟨hsum, ?_⟩
  unfold expectedAttempts
  calc ∑' j, ∏ i ∈ Finset.range j, (1 - s i) ≤ ∑' j : ℕ, (1 - p) ^ j :=
        Summable.tsum_le_tsum hle hsum hg
    _ = 1 / p := by
        rw [tsum_geometric_of_lt_one (by linarith) (by linarith)]
        rw [one_div, sub_sub_cancel]

/-- Constant success probability `q`: exactly `1/q` attempts (geometric distribution). -/
theorem expectedAttempts_const (q : ℝ) (hq : 0 < q) (hq1 : q ≤ 1) :
    expectedAttempts (fun _ => q) = 1 / q := by
  unfold expectedAttempts
  simp only [Finset.prod_const, Finset.card_range]
  rw [tsum_geometric_of_lt_one (by linarith) (by linarith), one_div, sub_sub_cancel]

/-- The mean of the geometric distribution with success probability `q` is `1/q`. -/
theorem geometric_mean (q : ℝ) (hq : 0 < q) (hq1 : q ≤ 1) :
    ∑' j : ℕ, ((j : ℝ) + 1) * (q * (1 - q) ^ j) = 1 / q := by
  have hr : ‖(1 - q : ℝ)‖ < 1 := by
    rw [Real.norm_eq_abs, abs_of_nonneg (by linarith)]; linarith
  have h1 : Summable (fun j : ℕ => (j : ℝ) * (1 - q) ^ j) := by
    have := (hasSum_coe_mul_geometric_of_norm_lt_one hr).summable
    exact this
  have h2 : Summable (fun j : ℕ => (1 - q) ^ j) :=
    summable_geometric_of_lt_one (by linarith) (by linarith)
  have e : (fun j : ℕ => ((j : ℝ) + 1) * (q * (1 - q) ^ j))
      = fun j : ℕ => q * ((j : ℝ) * (1 - q) ^ j) + q * (1 - q) ^ j := by
    funext j; ring
  rw [e, Summable.tsum_add (h1.mul_left q) (h2.mul_left q), tsum_mul_left, tsum_mul_left,
    tsum_coe_mul_geometric_of_norm_lt_one hr, tsum_geometric_of_lt_one (by linarith) (by linarith)]
  rw [sub_sub_cancel]
  field_simp
  ring

/-- **Proposition 1** (ideal device). If every attempt of round `t` succeeds with
probability `s t j ∈ [q t, 1]`, `q t > 0`, the expected number of attempts is at most
`∑_t 1/q t`, with equality when every attempt succeeds with probability exactly `q t`. -/
theorem proposition_1 {T : ℕ} (s : Fin T → ℕ → ℝ) (q : Fin T → ℝ) (hq : ∀ t, 0 < q t)
    (hs : ∀ t j, q t ≤ s t j ∧ s t j ≤ 1) :
    ∑ t, expectedAttempts (s t) ≤ ∑ t, 1 / q t ∧
      ((∀ t j, s t j = q t) → ∑ t, expectedAttempts (s t) = ∑ t, 1 / q t) := by
  refine ⟨Finset.sum_le_sum (fun t _ => (attempts_bound (s t) (q t) (hq t) (hs t)).2), ?_⟩
  intro h
  apply Finset.sum_congr rfl
  intro t _
  have : s t = fun _ => q t := funext (h t)
  rw [this]
  exact expectedAttempts_const (q t) (hq t) ((hs t 0).1.trans (hs t 0).2)

/-! ## Theorem 1, number of attempts; the product bound for the total error -/

/-- **Theorem 1, Eq. (8)**, with history dependence inside each round: attempt `j` of
round `t` has actual outcome distribution `O' t j` (which may depend in any way on the
earlier failures) within `η t` of an ideal distribution `O t j` that succeeds with
probability at least `q t > η t`. Then the expected number of attempts, as the sum over
rounds of the tail sums, is at most `∑_t 1/(q_t - η_t)`. -/
theorem theorem_1_attempts {C : Type*} [Fintype C] {T : ℕ}
    (O O' : Fin T → ℕ → Option C → ℝ) (q η : Fin T → ℝ)
    (hO : ∀ t j, IsDist (O t j)) (hO' : ∀ t j, IsDist (O' t j))
    (hq : ∀ t j, q t ≤ succ (O t j)) (hη : ∀ t j, tv (O t j) (O' t j) ≤ η t)
    (hlt : ∀ t, η t < q t) :
    ∑ t, expectedAttempts (fun j => succ (O' t j)) ≤ ∑ t, 1 / (q t - η t) := by
  apply Finset.sum_le_sum
  intro t _
  refine (attempts_bound _ (q t - η t) (by linarith [hlt t]) (fun j => ⟨?_, ?_⟩)).2
  · have := succ_ge_of_tv (hO t j) (hO' t j) (hη t j)
    linarith [hq t j]
  · exact succ_le_one (hO' t j)

/-- The history-dependent example: first attempt succeeds with probability `1/4`, every
repeated attempt with `1/5`. One round takes `19/4` attempts, ten rounds `47.5`. -/
theorem history_dependent_example :
    expectedAttempts (fun i => if i = 0 then (1 / 4 : ℝ) else 1 / 5) = 19 / 4 ∧
      10 * (19 / 4 : ℝ) = 47.5 := by
  refine ⟨?_, by norm_num⟩
  set s : ℕ → ℝ := fun i => if i = 0 then (1 / 4 : ℝ) else 1 / 5 with hs
  have hb := attempts_bound s (1 / 5) (by norm_num)
    (fun i => by by_cases h : i = 0 <;> simp [hs, h] <;> norm_num)
  unfold expectedAttempts
  rw [hb.1.tsum_eq_zero_add]
  have e : ∀ j : ℕ, ∏ i ∈ Finset.range (j + 1), (1 - s i) = 3 / 4 * (4 / 5 : ℝ) ^ j := by
    intro j
    rw [Finset.prod_range_succ']
    simp only [hs, Nat.add_one_ne_zero, if_false, if_true, Finset.prod_const,
      Finset.card_range]
    norm_num
    ring
  simp only [e, Finset.range_zero, Finset.prod_empty]
  rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
  norm_num

theorem joint_snoc {C : Type*} (c0 : C) (K : ℕ → C → C → ℝ) (n : ℕ) (p : Fin n → C) (x : C) :
    joint c0 K (n + 1) (Fin.snoc p x) = joint c0 K n p * K n (lastOr c0 p) x := by
  simp only [joint, Fin.init_snoc, Fin.snoc_last]

theorem sum_snoc {C : Type*} [Fintype C] [DecidableEq C] (n : ℕ) (F : (Fin (n + 1) → C) → ℝ) :
    ∑ f, F f = ∑ p : Fin n → C, ∑ x, F (Fin.snoc p x) := by
  rw [← Fintype.sum_equiv (Fin.snocEquiv (fun _ => C)) (fun xp => F (Fin.snoc xp.2 xp.1)) F
    (fun xp => rfl), Fintype.sum_prod_type, Finset.sum_comm]

theorem joint_isDist {C : Type*} [Fintype C] [DecidableEq C] (c0 : C) (K : ℕ → C → C → ℝ)
    (hK : ∀ t c, IsDist (K t c)) (n : ℕ) : IsDist (joint c0 K n) := by
  induction n with
  | zero =>
    refine ⟨fun _ => by simp [joint], ?_⟩
    simp [joint]
  | succ n ih =>
    refine ⟨fun f => ?_, ?_⟩
    · exact mul_nonneg (ih.1 _) ((hK _ _).1 _)
    · rw [sum_snoc]
      simp only [joint_snoc, ← Finset.mul_sum, (hK _ _).2, mul_one]
      exact ih.2

/-- Pointwise step of the coupling: `|a k - b k'| ≤ min a b |k - k'| + (a - m) k + (b - m) k'`. -/
theorem abs_mul_sub_le (a b k k' : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hk : 0 ≤ k) (hk' : 0 ≤ k') :
    |a * k - b * k'| ≤ min a b * |k - k'| + (a - min a b) * k + (b - min a b) * k' := by
  rcases le_total a b with h | h
  · rw [min_eq_left h, sub_self, zero_mul, add_zero]
    have e : a * k - b * k' = a * (k - k') + -((b - a) * k') := by ring
    rw [e]
    refine (abs_add_le _ _).trans (le_of_eq ?_)
    rw [abs_neg, abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg (sub_nonneg.2 h),
      abs_of_nonneg hk']
  · rw [min_eq_right h, sub_self, zero_mul, add_zero]
    have e : a * k - b * k' = b * (k - k') + (a - b) * k := by ring
    rw [e]
    refine (abs_add_le _ _).trans (le_of_eq ?_)
    rw [abs_mul, abs_mul, abs_of_nonneg hb, abs_of_nonneg (sub_nonneg.2 h), abs_of_nonneg hk]

theorem min_eq_half (a b : ℝ) : min a b = (a + b - |a - b|) / 2 := by
  rcases le_total a b with h | h
  · rw [min_eq_left h, abs_of_nonpos (by linarith)]; ring
  · rw [min_eq_right h, abs_of_nonneg (by linarith)]; ring

/-- One round of the product bound: `d_{n+1} ≤ d_n + e (1 - d_n)`. -/
theorem joint_step {C : Type*} [Fintype C] [DecidableEq C] (c0 : C) (K K' : ℕ → C → C → ℝ)
    (hK : ∀ t c, IsDist (K t c)) (hK' : ∀ t c, IsDist (K' t c)) (n : ℕ) (e : ℝ)
    (he : ∀ c, tv (K n c) (K' n c) ≤ e) :
    tv (joint c0 K (n + 1)) (joint c0 K' (n + 1))
      ≤ tv (joint c0 K n) (joint c0 K' n) + e * (1 - tv (joint c0 K n) (joint c0 K' n)) := by
  have hμ := joint_isDist c0 K hK n
  have hμ' := joint_isDist c0 K' hK' n
  set μ := joint c0 K n with hμdef
  set μ' := joint c0 K' n with hμ'def
  have inner : ∀ p : Fin n → C,
      ∑ x, |μ p * K n (lastOr c0 p) x - μ' p * K' n (lastOr c0 p) x|
        ≤ min (μ p) (μ' p) * (2 * e) + |μ p - μ' p| := by
    intro p
    set k := K n (lastOr c0 p)
    set k' := K' n (lastOr c0 p)
    have hk := hK n (lastOr c0 p)
    have hk' := hK' n (lastOr c0 p)
    calc ∑ x, |μ p * k x - μ' p * k' x|
        ≤ ∑ x, (min (μ p) (μ' p) * |k x - k' x| + (μ p - min (μ p) (μ' p)) * k x
            + (μ' p - min (μ p) (μ' p)) * k' x) :=
          Finset.sum_le_sum (fun x _ =>
            abs_mul_sub_le _ _ _ _ (hμ.1 p) (hμ'.1 p) (hk.1 x) (hk'.1 x))
      _ = min (μ p) (μ' p) * (2 * tv k k') + (μ p - min (μ p) (μ' p))
            + (μ' p - min (μ p) (μ' p)) := by
          rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
            ← Finset.mul_sum, ← Finset.mul_sum, hk.2, hk'.2]
          unfold tv
          ring
      _ ≤ min (μ p) (μ' p) * (2 * e) + |μ p - μ' p| := by
          have hm : 0 ≤ min (μ p) (μ' p) := le_min (hμ.1 p) (hμ'.1 p)
          have h1 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (he (lastOr c0 p))
            (by norm_num : (0 : ℝ) ≤ 2)) hm
          rw [min_eq_half (μ p) (μ' p)] at h1 ⊢
          linarith
  have hsum := Finset.sum_le_sum (fun p (_ : p ∈ Finset.univ) => inner p)
  rw [Finset.sum_add_distrib, ← Finset.sum_mul] at hsum
  have hmin : ∑ p, min (μ p) (μ' p) = 1 - tv μ μ' := by
    simp only [min_eq_half, ← Finset.sum_div, Finset.sum_sub_distrib, Finset.sum_add_distrib,
      hμ.2, hμ'.2, tv]
    ring
  rw [hmin] at hsum
  unfold tv at hsum ⊢
  rw [sum_snoc]
  simp only [joint_snoc]
  rw [← hμdef, ← hμ'def]
  nlinarith

/-- **Product bound** (the composition step of Theorem 1, Eq. (9)): if round `t` changes the
conclusion kernel by at most `e t` in total variation for every premise, the joint
distributions of the first `n` conclusions differ by at most `1 - ∏_{t<n} (1 - e t)`. -/
theorem product_bound {C : Type*} [Fintype C] [DecidableEq C] (c0 : C) (K K' : ℕ → C → C → ℝ)
    (hK : ∀ t c, IsDist (K t c)) (hK' : ∀ t c, IsDist (K' t c)) (e : ℕ → ℝ)
    (he : ∀ t c, tv (K t c) (K' t c) ≤ e t) (he1 : ∀ t, e t ≤ 1)
    (n : ℕ) :
    tv (joint c0 K n) (joint c0 K' n) ≤ 1 - ∏ t ∈ Finset.range n, (1 - e t) := by
  induction n with
  | zero => simp [tv, joint]
  | succ n ih =>
    have hs := joint_step c0 K K' hK hK' n (e n) (he n)
    rw [Finset.prod_range_succ]
    have h1 : 0 ≤ 1 - e n := by linarith [he1 n]
    have := mul_le_mul_of_nonneg_right (show ∏ t ∈ Finset.range n, (1 - e t)
      ≤ 1 - tv (joint c0 K n) (joint c0 K' n) by linarith) h1
    nlinarith

/-! ## Theorem 1, total error (premise-dependent devices), and its tightness -/

theorem condSucc_isDist {C : Type*} [Fintype C] {P : Option C → ℝ} (hP : IsDist P)
    (hq : 0 < succ P) : IsDist (condSucc P) := by
  refine ⟨fun c => div_nonneg (hP.1 _) hq.le, ?_⟩
  simp only [condSucc]
  rw [← Finset.sum_div]
  exact div_self hq.ne'

/-- **Theorem 1, Eq. (9)** for devices whose outcome distribution depends on the history
only through the premise (the last conclusion). Every ideal attempt of round `t` succeeds
with probability at least `q t`, and the actual outcome distribution is within `η t < q t`
of the ideal one. Then the joint distributions of the first `n` conclusions are within
`1 - ∏_{t<n} (1 - η_t/q_t)`. -/
theorem theorem_1_reliability {C : Type*} [Fintype C] [DecidableEq C] (c0 : C)
    (O O' : ℕ → C → Option C → ℝ) (q η : ℕ → ℝ)
    (hO : ∀ t c, IsDist (O t c)) (hO' : ∀ t c, IsDist (O' t c))
    (hq : ∀ t c, q t ≤ succ (O t c)) (hη : ∀ t c, tv (O t c) (O' t c) ≤ η t)
    (hη0 : ∀ t, 0 ≤ η t) (hlt : ∀ t, η t < q t) (n : ℕ) :
    tv (joint c0 (concKernel O) n) (joint c0 (concKernel O') n)
      ≤ 1 - ∏ t ∈ Finset.range n, (1 - η t / q t) := by
  have hqpos : ∀ t, 0 < q t := fun t => lt_of_le_of_lt (hη0 t) (hlt t)
  have hs : ∀ t c, 0 < succ (O t c) := fun t c => lt_of_lt_of_le (hqpos t) (hq t c)
  have hs' : ∀ t c, 0 < succ (O' t c) := fun t c => by
    have := succ_ge_of_tv (hO t c) (hO' t c) (hη t c)
    linarith [hq t c, hlt t]
  refine product_bound c0 _ _ (fun t c => condSucc_isDist (hO t c) (hs t c))
    (fun t c => condSucc_isDist (hO' t c) (hs' t c)) (fun t => η t / q t) (fun t c => ?_)
    (fun t => (div_le_one (hqpos t)).2 (hlt t).le) n
  have h1 := lemma_1_heralded (hO t c) (hO' t c) (hs t c) (hs' t c)
  refine (h1.trans (min_le_right _ _)).trans ?_
  have hm : q t ≤ max (succ (O t c)) (succ (O' t c)) := (hq t c).trans (le_max_left _ _)
  calc tv (O t c) (O' t c) / max (succ (O t c)) (succ (O' t c))
      ≤ η t / max (succ (O t c)) (succ (O' t c)) :=
        div_le_div_of_nonneg_right (hη t c) ((hqpos t).le.trans hm)
    _ ≤ η t / q t := div_le_div_of_nonneg_left (hη0 t) (hqpos t) hm

/-- Total variation distance to a point mass. -/
theorem tv_point {ι : Type*} [Fintype ι] [DecidableEq ι] {μ : ι → ℝ} (hμ : IsDist μ) (x0 : ι) :
    tv μ (fun x => if x = x0 then 1 else 0) = 1 - μ x0 := by
  have hle : μ x0 ≤ 1 := by
    rw [← hμ.2]
    exact Finset.single_le_sum (fun x _ => hμ.1 x) (Finset.mem_univ x0)
  have hrest : ∑ x ∈ Finset.univ.erase x0, μ x = 1 - μ x0 := by
    rw [← hμ.2, ← Finset.add_sum_erase _ _ (Finset.mem_univ x0)]; ring
  unfold tv
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ x0)]
  have e : ∑ x ∈ Finset.univ.erase x0, |μ x - (if x = x0 then 1 else 0)|
      = ∑ x ∈ Finset.univ.erase x0, μ x := by
    apply Finset.sum_congr rfl
    intro x hx
    rw [if_neg (Finset.ne_of_mem_erase hx), sub_zero, abs_of_nonneg (hμ.1 x)]
  rw [e, hrest]
  beta_reduce
  rw [if_pos rfl, abs_of_nonpos (by linarith)]
  ring

theorem snoc_eq_const_iff {n : ℕ} (p : Fin n → Bool) (x : Bool) :
    Fin.snoc (α := fun _ => Bool) p x = (fun _ => false) ↔ p = (fun _ => false) ∧ x = false := by
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · have := congrArg Fin.init h
      rwa [Fin.init_snoc] at this
    · have := congrFun h (Fin.last n)
      rwa [Fin.snoc_last] at this
  · rintro ⟨rfl, rfl⟩
    funext i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp only [Fin.snoc_last]
    · simp only [Fin.snoc_castSucc]

theorem lastOr_const {n : ℕ} : lastOr false (fun _ : Fin n => false) = false := by
  unfold lastOr; split <;> rfl

/-- **Tightness of Theorem 1.** The two-conclusion construction of the paper: both devices
are valid inputs of Theorem 1 with parameters `q t`, `η t`; the actual device needs exactly
`1/(q_t - η_t)` attempts per round, and the joint distributions of the first `n`
conclusions are exactly `1 - ∏_{t<n} (1 - η_t/q_t)` apart. -/
theorem theorem_1_tight_arch (q η : ℕ → ℝ) (hη0 : ∀ t, 0 ≤ η t) (hlt : ∀ t, η t < q t)
    (hq1 : ∀ t, q t ≤ 1) :
    (∀ t c, IsDist (tightIdeal q η t c)) ∧ (∀ t c, IsDist (tightActual q η t c)) ∧
    (∀ t c, q t ≤ succ (tightIdeal q η t c)) ∧
    (∀ t c, tv (tightIdeal q η t c) (tightActual q η t c) ≤ η t) ∧
    (∀ t, expectedAttempts (fun _ => succ (tightActual q η t false)) = 1 / (q t - η t)) ∧
    (∀ n, tv (joint false (concKernel (tightIdeal q η)) n)
        (joint false (concKernel (tightActual q η)) n)
      = 1 - ∏ t ∈ Finset.range n, (1 - η t / q t)) := by
  have hqpos : ∀ t, 0 < q t := fun t => lt_of_le_of_lt (hη0 t) (hlt t)
  have hI : ∀ t c, IsDist (tightIdeal q η t c) := by
    intro t c
    refine ⟨fun o => ?_, ?_⟩
    · cases c <;> rcases o with _ | _ | _ <;> simp [tightIdeal] <;>
        linarith [hη0 t, hlt t, hq1 t]
    · cases c <;> simp [tightIdeal, Fintype.sum_option]
  have hA : ∀ t c, IsDist (tightActual q η t c) := by
    intro t c
    refine ⟨fun o => ?_, ?_⟩
    · cases c <;> rcases o with _ | _ | _ <;> simp [tightActual] <;>
        linarith [hη0 t, hlt t, hq1 t]
    · cases c <;> simp [tightActual, Fintype.sum_option]
  have sI : ∀ t c, succ (tightIdeal q η t c) = q t := by
    intro t c; cases c <;> simp [succ, tightIdeal]
  have sA : succ (tightActual q η 0 false) = q 0 - η 0 ∧
      ∀ t, succ (tightActual q η t false) = q t - η t := by
    refine ⟨by simp [succ, tightActual], fun t => by simp [succ, tightActual]⟩
  have hidealB : ∀ t, concKernel (tightIdeal q η) t false false = 1 - η t / q t := by
    intro t
    simp only [concKernel, condSucc, sI]
    simp only [tightIdeal]
    field_simp [(hqpos t).ne']
  have hact : ∀ t x, concKernel (tightActual q η) t false x = if x = false then 1 else 0 := by
    intro t x
    have hpos : 0 < q t - η t := by linarith [hlt t]
    simp only [concKernel, condSucc, sA.2 t]
    cases x <;> simp [tightActual, hpos.ne']
  refine ⟨hI, hA, fun t c => (sI t c).ge, fun t c => ?_, fun t => ?_, fun n => ?_⟩
  · cases c
    · simp only [tv, tightIdeal, tightActual, Fintype.sum_option, Fintype.univ_bool]
      simp
      rw [abs_of_nonneg (hη0 t)]
    · simp [tv, tightIdeal, tightActual, Fintype.sum_option, hη0 t]
  · rw [sA.2 t]
    exact expectedAttempts_const _ (by linarith [hlt t]) (by linarith [hq1 t, hη0 t])
  · have hJA : ∀ m (f : Fin m → Bool), joint false (concKernel (tightActual q η)) m f
        = if f = (fun _ => false) then 1 else 0 := by
      intro m
      induction m with
      | zero => intro f; simp [joint, Subsingleton.elim f (fun _ => false)]
      | succ m ih =>
        intro f
        rw [← Fin.snoc_init_self f, joint_snoc, ih]
        by_cases hp : Fin.init f = (fun _ => false)
        · rw [if_pos hp, hp, lastOr_const, hact, one_mul]
          simp only [snoc_eq_const_iff, true_and]
        · rw [if_neg hp, zero_mul, if_neg]
          rw [snoc_eq_const_iff]
          exact fun h => hp h.1
    have hJI : ∀ m, joint false (concKernel (tightIdeal q η)) m (fun _ => false)
        = ∏ t ∈ Finset.range m, (1 - η t / q t) := by
      intro m
      induction m with
      | zero => simp [joint]
      | succ m ih =>
        have e : (fun _ : Fin (m + 1) => false)
            = Fin.snoc (α := fun _ => Bool) (fun _ : Fin m => false) false :=
          ((snoc_eq_const_iff _ _).2 ⟨rfl, rfl⟩).symm
        rw [e, joint_snoc, ih, lastOr_const, hidealB, Finset.prod_range_succ]
    have hJ : joint false (concKernel (tightActual q η)) n
        = fun f => if f = (fun _ => false) then 1 else 0 := funext (hJA n)
    have hdist := joint_isDist false (concKernel (tightIdeal q η))
      (fun t c => condSucc_isDist (hI t c) (by rw [sI]; exact hqpos t)) n
    rw [hJ, tv_point hdist, hJI]

/-! ## Corollary 2 and Example 1 -/

/-- **Corollary 2** (one correct conclusion). Outcomes: `0` the correct conclusion, `1` a
wrong conclusion (all wrong conclusions merged), `2` the heralded failure. The ideal attempt
is `(q, 0, 1 - q)`. Among actual attempts `(q̃ - w, w, 1 - q̃)` with success probability `q̃`
and attempt error at most `η`, the largest conditional probability `w/q̃` of a wrong
conclusion is `(η - max (q - q̃) 0)/q̃`, for every feasible `q - η ≤ q̃ ≤ min 1 (q + η)`. -/
theorem corollary_2 (q η qt : ℝ) (hη : 0 ≤ η) (hηq : η < q) (hlo : q - η ≤ qt)
    (hhi : qt ≤ min 1 (q + η)) :
    IsGreatest {e : ℝ | ∃ w : ℝ, 0 ≤ w ∧ w ≤ qt ∧
        tv ![q, 0, 1 - q] ![qt - w, w, 1 - qt] ≤ η ∧ e = w / qt}
      ((η - max (q - qt) 0) / qt) := by
  have hqt : 0 < qt := by linarith
  have hhi1 : qt ≤ q + η := hhi.trans (min_le_right _ _)
  have tv3 : ∀ w, tv ![q, 0, 1 - q] ![qt - w, w, 1 - qt]
      = (|q - (qt - w)| + |0 - w| + |1 - q - (1 - qt)|) / 2 := by
    intro w
    simp [tv, Fin.sum_univ_three]
  refine ⟨⟨η - max (q - qt) 0, ?_, ?_, ?_, rfl⟩, ?_⟩
  · rcases le_total (q - qt) 0 with h | h
    · rw [max_eq_right h, sub_zero]; exact hη
    · rw [max_eq_left h]; linarith
  · rcases le_total (q - qt) 0 with h | h
    · rw [max_eq_right h]; linarith
    · rw [max_eq_left h]; linarith
  · rw [tv3]
    rcases le_total (q - qt) 0 with h | h
    · rw [max_eq_right h, sub_zero, abs_of_nonneg (by linarith : (0 : ℝ) ≤ q - (qt - η)),
        zero_sub, abs_neg, abs_of_nonneg hη,
        abs_of_nonneg (by linarith : (0 : ℝ) ≤ 1 - q - (1 - qt))]
      linarith
    · rw [max_eq_left h, abs_of_nonneg (by linarith : (0 : ℝ) ≤ q - (qt - (η - (q - qt)))),
        zero_sub, abs_neg, abs_of_nonneg (by linarith : (0 : ℝ) ≤ η - (q - qt)),
        abs_of_nonpos (by linarith : 1 - q - (1 - qt) ≤ 0)]
      linarith
  · rintro e ⟨w, hw0, _, htv, rfl⟩
    rw [tv3] at htv
    apply div_le_div_of_nonneg_right _ hqt.le
    have a1 := le_abs_self (q - (qt - w))
    have a2 := neg_abs_le (q - (qt - w))
    have a3 : |0 - w| = w := by rw [zero_sub, abs_neg, abs_of_nonneg hw0]
    have a4 := le_abs_self (1 - q - (1 - qt))
    have a5 := neg_abs_le (1 - q - (1 - qt))
    rcases le_total (q - qt) 0 with h | h
    · rw [max_eq_right h]; linarith
    · rw [max_eq_left h]; linarith

/-- Example 1 (spacing of the checkpoints), with `q = 1/2` and twenty unitaries:
checkpoint after every unitary `40`; one measurement at the end `20/q^20`; restart from
round one `(q^{-20} - 1)/(1 - q) = 2097150`; a checkpoint after every fifth unitary `640`. -/
theorem example_1_costs :
    (20 : ℝ) / (1 / 2) = 40 ∧ (20 : ℝ) / (1 / 2) ^ 20 = 20971520 ∧
      (((1 / 2 : ℝ) ^ 20)⁻¹ - 1) / (1 - 1 / 2) = 2097150 ∧
      (4 : ℝ) * (5 / (1 / 2) ^ 5) = 640 := by
  norm_num

/-! ## Proposition 2: minimum-cost allocation (parts 1 and 2) -/

theorem phi_eq_inv (al x : ℝ) (hx : 0 < x) :
    phi al x = (Real.exp (-x) * (1 - Real.exp (-x)) ^ al)⁻¹ := by
  have hu : Real.exp (-x) < 1 := by
    rw [← Real.exp_zero]; exact Real.exp_lt_exp.2 (by linarith)
  unfold phi
  rw [Real.rpow_neg (by linarith), mul_inv, Real.exp_neg, inv_inv]

/-- The minimum value `φ(ln(1+α)) = (1+α)^{1+α} α^{-α}`. -/
theorem phi_min_value (al : ℝ) (hal : 0 < al) :
    phi al (Real.log (1 + al)) = (1 + al) ^ (1 + al) * al ^ (-al) := by
  have h1 : (0 : ℝ) < 1 + al := by linarith
  unfold phi
  rw [Real.exp_log h1, Real.exp_neg, Real.exp_log h1,
    show 1 - (1 + al)⁻¹ = al / (1 + al) by field_simp; ring,
    Real.div_rpow hal.le h1.le, Real.rpow_add h1, Real.rpow_one,
    Real.rpow_neg hal.le, Real.rpow_neg h1.le]
  field_simp

/-- **Proposition 2, part 1** (minimum): `φ` is minimized on `x > 0` at `x = ln(1+α)`. -/
theorem phi_ge_min (al x : ℝ) (hal : 0 < al) (hx : 0 < x) :
    phi al (Real.log (1 + al)) ≤ phi al x := by
  have h1 : (0 : ℝ) < 1 + al := by linarith
  set u := Real.exp (-x) with hu_def
  have hu0 : 0 < u := Real.exp_pos _
  have hu1 : u < 1 := by
    rw [hu_def, ← Real.exp_zero]; exact Real.exp_lt_exp.2 (by linarith)
  set p1 := (1 + al) * u
  set p2 := (1 + al) * (1 - u) / al
  have hp1 : 0 ≤ p1 := by positivity
  have hp2 : 0 ≤ p2 := div_nonneg (mul_nonneg h1.le (by linarith)) hal.le
  have amgm := Real.geom_mean_le_arith_mean2_weighted (w₁ := 1 / (1 + al))
    (w₂ := al / (1 + al)) (p₁ := p1) (p₂ := p2) (by positivity) (by positivity) hp1 hp2
    (by field_simp)
  have hsum : 1 / (1 + al) * p1 + al / (1 + al) * p2 = 1 := by
    simp only [p1, p2]; field_simp; ring
  rw [hsum] at amgm
  have hpow : (p1 ^ (1 / (1 + al)) * p2 ^ (al / (1 + al))) ^ (1 + al) ≤ 1 :=
    Real.rpow_le_one (by positivity) amgm h1.le
  rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hp1, ← Real.rpow_mul hp2,
    show 1 / (1 + al) * (1 + al) = 1 by field_simp,
    show al / (1 + al) * (1 + al) = al by field_simp, Real.rpow_one] at hpow
  have hp2' : p2 ^ al = (1 + al) ^ al * (1 - u) ^ al / al ^ al := by
    simp only [p2]
    rw [Real.div_rpow (mul_nonneg h1.le (by linarith)) hal.le,
      Real.mul_rpow h1.le (by linarith)]
  rw [hp2'] at hpow
  set m := u * (1 - u) ^ al with hm
  have hm0 : 0 < m := mul_pos hu0 (Real.rpow_pos_of_pos (by linarith) _)
  have hV : (1 + al) ^ (1 + al) * al ^ (-al) * m ≤ 1 := by
    have hal' : 0 < al ^ al := Real.rpow_pos_of_pos hal _
    rw [Real.rpow_add h1, Real.rpow_one, Real.rpow_neg hal.le]
    have e : (1 + al) * (1 + al) ^ al * (al ^ al)⁻¹ * m
        = p1 * ((1 + al) ^ al * (1 - u) ^ al / al ^ al) := by
      simp only [p1, hm]; field_simp
    rw [e]; exact hpow
  rw [phi_min_value al hal, phi_eq_inv al x hx, ← hu_def, ← hm]
  calc (1 + al) ^ (1 + al) * al ^ (-al)
      = ((1 + al) ^ (1 + al) * al ^ (-al) * m) * m⁻¹ := by field_simp
    _ ≤ 1 * m⁻¹ := mul_le_mul_of_nonneg_right hV (inv_nonneg.2 hm0.le)
    _ = m⁻¹ := one_mul _

/-- **Proposition 2, part 1** (change of variables): with `η = q (1 - e^{-x})`,
`a η^{-α}/(q - η) = (a/q^{1+α}) φ(x)`. -/
theorem cost_change_of_variables (al a q x : ℝ) (hq : 0 < q) (hx : 0 < x) :
    a * (q * (1 - Real.exp (-x))) ^ (-al) / (q - q * (1 - Real.exp (-x)))
      = a / q ^ (1 + al) * phi al x := by
  have hu0 : 0 < Real.exp (-x) := Real.exp_pos _
  have hu1 : Real.exp (-x) < 1 := by
    rw [← Real.exp_zero]; exact Real.exp_lt_exp.2 (by linarith)
  have hqa : 0 < q ^ al := Real.rpow_pos_of_pos hq _
  rw [phi_eq_inv al x hx, Real.mul_rpow hq.le (by linarith), Real.rpow_neg hq.le,
    Real.rpow_neg (by linarith), Real.rpow_add hq, Real.rpow_one]
  have hr : 0 < (1 - Real.exp (-x)) ^ al := Real.rpow_pos_of_pos (by linarith) _
  field_simp
  ring

theorem logShare_pos (q η : ℝ) (hη : 0 < η) (hηq : η < q) : 0 < logShare q η := by
  have hq : 0 < q := hη.trans hηq
  unfold logShare
  have h1 : 0 < 1 - η / q := by rw [sub_pos, div_lt_one hq]; exact hηq
  have h2 : 1 - η / q < 1 := by have := div_pos hη hq; linarith
  have := Real.log_neg h1 h2
  linarith

theorem eta_of_logShare (q η : ℝ) (hη : 0 < η) (hηq : η < q) :
    q * (1 - Real.exp (-logShare q η)) = η := by
  have hq : 0 < q := hη.trans hηq
  have h1 : 0 < 1 - η / q := by rw [sub_pos, div_lt_one hq]; exact hηq
  unfold logShare
  rw [neg_neg, Real.exp_log h1]
  field_simp
  ring

theorem cost_term_eq (al a q η : ℝ) (hη : 0 < η) (hηq : η < q) :
    a * η ^ (-al) / (q - η) = a / q ^ (1 + al) * phi al (logShare q η) := by
  have hq : 0 < q := hη.trans hηq
  have := cost_change_of_variables al a q (logShare q η) hq (logShare_pos q η hη hηq)
  rwa [eta_of_logShare q η hη hηq] at this

/-- **Proposition 2, part 2** (non-binding constraint). For `g_t(η) = a_t η^{-α}` every
allocation with `0 < η_t < q_t` has guaranteed cost at least
`(1+α)^{1+α} α^{-α} ∑_t a_t/q_t^{1+α}`; the allocation `η_t = α q_t/(1+α)` attains it,
and it uses the logarithmic budget `T ln(1+α)`. -/
theorem proposition_2_unconstrained {T : ℕ} (al : ℝ) (a q η : Fin T → ℝ) (hal : 0 < al)
    (ha : ∀ t, 0 ≤ a t) (hη : ∀ t, 0 < η t ∧ η t < q t) (hq : ∀ t, 0 < q t) :
    (1 + al) ^ (1 + al) * al ^ (-al) * ∑ t, a t / q t ^ (1 + al) ≤ guaranteedCost al a q η ∧
      guaranteedCost al a q (fun t => al * q t / (1 + al))
        = (1 + al) ^ (1 + al) * al ^ (-al) * ∑ t, a t / q t ^ (1 + al) ∧
      ∑ t, logShare (q t) (al * q t / (1 + al)) = T * Real.log (1 + al) := by
  have h1 : (0 : ℝ) < 1 + al := by linarith
  have hstar : ∀ t, 0 < al * q t / (1 + al) ∧ al * q t / (1 + al) < q t := by
    intro t
    refine ⟨by have := hq t; positivity, ?_⟩
    rw [div_lt_iff₀ h1]; nlinarith [hq t]
  have hls : ∀ t, logShare (q t) (al * q t / (1 + al)) = Real.log (1 + al) := by
    intro t
    unfold logShare
    rw [show 1 - al * q t / (1 + al) / q t = (1 + al)⁻¹ by
      field_simp [(hq t).ne']; ring, Real.log_inv, neg_neg]
  refine ⟨?_, ?_, ?_⟩
  · unfold guaranteedCost
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro t _
    rw [cost_term_eq al (a t) (q t) (η t) (hη t).1 (hη t).2]
    have hc : 0 ≤ a t / q t ^ (1 + al) := div_nonneg (ha t) (Real.rpow_nonneg (hq t).le _)
    have := mul_le_mul_of_nonneg_left
      (phi_ge_min al _ hal (logShare_pos _ _ (hη t).1 (hη t).2)) hc
    rw [phi_min_value al hal] at this
    linarith
  · unfold guaranteedCost
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro t _
    rw [cost_term_eq al (a t) (q t) _ (hstar t).1 (hstar t).2, hls, phi_min_value al hal]
    ring
  · simp only [hls, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

end GaspariniIacopetta2026

open Finset

set_option linter.unreachableTactic false in
set_option linter.unusedTactic false in
set_option linter.unnecessarySeqFocus false in
open GaspariniIacopetta2026 in
theorem solution (q η : ℕ → ℝ) (hη0 : ∀ t, 0 ≤ η t) (hlt : ∀ t, η t < q t)
    (hq1 : ∀ t, q t ≤ 1) :
    (∀ t c, IsDist (tightIdeal q η t c)) ∧ (∀ t c, IsDist (tightActual q η t c)) ∧
    (∀ t c, q t ≤ succ (tightIdeal q η t c)) ∧
    (∀ t c, tv (tightIdeal q η t c) (tightActual q η t c) ≤ η t) ∧
    (∀ t, expectedAttempts (fun _ => succ (tightActual q η t false)) = 1 / (q t - η t)) ∧
    (∀ n, tv (joint false (concKernel (tightIdeal q η)) n)
        (joint false (concKernel (tightActual q η)) n)
      = 1 - ∏ t ∈ Finset.range n, (1 - η t / q t)) := by
  apply GaspariniIacopetta2026.theorem_1_tight_arch <;> assumption
