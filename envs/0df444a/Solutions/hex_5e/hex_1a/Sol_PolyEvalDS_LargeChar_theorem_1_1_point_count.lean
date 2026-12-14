-- Prove2me | solution 1 for PolyEvalDS.LargeChar.theorem_1_1_point_count
-- status  : ACCEPTED   (prove)
-- author  : @kaiyue
-- created : 2026-12-14T16:23:37.508855+00:00
-- url     : https://prove2.me/submissions/1533bd62-78d4-4d39-b113-8ec7b9ec3017

import Mathlib
import Definitions.hex_af.hex_21.Def_PolyEvalDS_LargeChar_Recursions

open PolyEvalDS.LargeChar

namespace P2M_5e1ac228

lemma log_curveSeq_succ_le (p d i : ℕ) (h : Real.log (curveSeq p d i) ≤ (d : ℝ)) :
    Real.log (curveSeq p d (i + 1)) =
      3 * Real.sqrt (Real.log (curveSeq p d i) * Real.log d) := by
  rw [curveSeq, if_pos h, Real.log_exp]

lemma log_curveSeq_succ_gt (p d i : ℕ) (h : (d : ℝ) < Real.log (curveSeq p d i)) :
    Real.log (curveSeq p d (i + 1)) =
      3 * Real.sqrt (Real.log (curveSeq p d i) * Real.log (Real.log (curveSeq p d i))) := by
  rw [curveSeq, if_neg (not_le.mpr h), Real.log_exp]

lemma one_le_log_of_three_le {x : ℝ} (hx : 3 ≤ x) : 1 ≤ Real.log x := by
  have he := Real.exp_one_lt_d9
  have h1 : Real.exp 1 ≤ x := by linarith
  have := Real.log_le_log (Real.exp_pos 1) h1
  rwa [Real.log_exp] at this

lemma one_le_sqrt_of_one_le {x : ℝ} (hx : 1 ≤ x) : 1 ≤ Real.sqrt x := by
  rw [show (1 : ℝ) = Real.sqrt 1 by simp]
  exact Real.sqrt_le_sqrt hx

lemma one_le_log_curveSeq (p d : ℕ) (hd : (3 : ℝ) ≤ d) (hp : 1 ≤ Real.log p) :
    ∀ i, 1 ≤ Real.log (curveSeq p d i) := by
  intro i
  induction i with
  | zero => simpa [curveSeq] using hp
  | succ i ih =>
    by_cases h : Real.log (curveSeq p d i) ≤ (d : ℝ)
    · rw [log_curveSeq_succ_le p d i h]
      have h1 : 1 ≤ Real.log d := one_le_log_of_three_le hd
      have h2 : 1 ≤ Real.log (curveSeq p d i) * Real.log d := by nlinarith
      have h3 := one_le_sqrt_of_one_le h2
      linarith
    · rw [not_le] at h
      rw [log_curveSeq_succ_gt p d i h]
      have h1 : 1 ≤ Real.log (Real.log (curveSeq p d i)) := one_le_log_of_three_le (by linarith)
      have h2 : 1 ≤ Real.log (curveSeq p d i) * Real.log (Real.log (curveSeq p d i)) := by
        nlinarith
      have h3 := one_le_sqrt_of_one_le h2
      linarith

lemma sqrt_div_mul_sqrt_mul {x y : ℝ} (hx : 0 ≤ x) (hy : 0 < y) :
    Real.sqrt (x / y) * Real.sqrt (x * y) = x := by
  rw [← Real.sqrt_mul (div_nonneg hx hy.le)]
  rw [show x / y * (x * y) = x * x by field_simp]
  exact Real.sqrt_mul_self hx

lemma ceil_factor_le {a D : ℝ} (ha : 1 ≤ a) (hD : 1 ≤ D) :
    D * (⌈a⌉₊ : ℝ) + 1 ≤ 3 * D * a := by
  have h1 : (⌈a⌉₊ : ℝ) < a + 1 := Nat.ceil_lt_add_one (by linarith)
  nlinarith

lemma factor_pos {a D : ℝ} (hD : 0 ≤ D) : 0 < D * (⌈a⌉₊ : ℝ) + 1 := by
  have : (0 : ℝ) ≤ (⌈a⌉₊ : ℝ) := Nat.cast_nonneg _
  positivity

lemma nine_log_le (x : ℝ) (hx : 400 ≤ x) : 9 * Real.log x ≤ x := by
  have hx0 : 0 ≤ x := by linarith
  have hs : Real.sqrt x * Real.sqrt x = x := Real.mul_self_sqrt hx0
  have hs20 : 20 ≤ Real.sqrt x := by
    rw [show (20 : ℝ) = Real.sqrt 400 by
      rw [show (400 : ℝ) = 20 * 20 by norm_num]; exact (Real.sqrt_mul_self (by norm_num)).symm]
    exact Real.sqrt_le_sqrt hx
  have hl : Real.log (Real.sqrt x) ≤ Real.sqrt x - 1 :=
    Real.log_le_sub_one_of_pos (by linarith)
  have hl2 : Real.log (Real.sqrt x) = Real.log x / 2 := Real.log_sqrt hx0
  nlinarith

/-- Phase 1. -/
lemma phase1 (p d k : ℕ) (hd : (3 : ℝ) ≤ d) (hpos : ∀ i, 1 ≤ Real.log (curveSeq p d i))
    (h1 : ∀ i < k, (d : ℝ) < Real.log (curveSeq p d i)) :
    ∀ j ≤ k, (∏ i ∈ Finset.range j,
          ((d : ℝ) * (⌈Real.sqrt (Real.log (curveSeq p d i) /
            Real.log (Real.log (curveSeq p d i)))⌉₊ : ℝ) + 1)) * Real.log (curveSeq p d j) ≤
        (9 * (d : ℝ)) ^ j * Real.log (curveSeq p d 0) := by
  intro j
  induction j with
  | zero => intro _; simp
  | succ j ih =>
    intro hj
    have hjk : j < k := by omega
    have ih' := ih (by omega)
    set L := Real.log (curveSeq p d j) with hL
    have hLd : (d : ℝ) < L := h1 j hjk
    have hL3 : 3 ≤ L := by linarith
    have hlogL : 1 ≤ Real.log L := one_le_log_of_three_le hL3
    have hlogL' : Real.log L ≤ L - 1 := Real.log_le_sub_one_of_pos (by linarith)
    have hnext : Real.log (curveSeq p d (j + 1)) = 3 * Real.sqrt (L * Real.log L) :=
      log_curveSeq_succ_gt p d j hLd
    set a := Real.sqrt (L / Real.log L) with ha
    have ha1 : 1 ≤ a := by
      apply one_le_sqrt_of_one_le
      rw [le_div_iff₀ (by linarith)]
      linarith
    have haL : a * Real.log (curveSeq p d (j + 1)) = 3 * L := by
      rw [hnext, ha]
      have := sqrt_div_mul_sqrt_mul (x := L) (y := Real.log L) (by linarith) (by linarith)
      linear_combination 3 * this
    have hf : (d : ℝ) * (⌈a⌉₊ : ℝ) + 1 ≤ 3 * d * a := ceil_factor_le ha1 (by linarith)
    have hnextpos : 0 < Real.log (curveSeq p d (j + 1)) := by linarith [hpos (j + 1)]
    have hprod_nonneg : 0 ≤ ∏ i ∈ Finset.range j,
          ((d : ℝ) * (⌈Real.sqrt (Real.log (curveSeq p d i) /
            Real.log (Real.log (curveSeq p d i)))⌉₊ : ℝ) + 1) := by
      apply Finset.prod_nonneg
      intro i _
      exact (factor_pos (by linarith)).le
    rw [Finset.prod_range_succ]
    set P := ∏ i ∈ Finset.range j,
          ((d : ℝ) * (⌈Real.sqrt (Real.log (curveSeq p d i) /
            Real.log (Real.log (curveSeq p d i)))⌉₊ : ℝ) + 1) with hP
    have key : ((d : ℝ) * (⌈a⌉₊ : ℝ) + 1) * Real.log (curveSeq p d (j + 1)) ≤ 9 * d * L := by
      calc ((d : ℝ) * (⌈a⌉₊ : ℝ) + 1) * Real.log (curveSeq p d (j + 1))
          ≤ (3 * d * a) * Real.log (curveSeq p d (j + 1)) :=
            mul_le_mul_of_nonneg_right hf hnextpos.le
        _ = 9 * d * L := by linear_combination 3 * (d : ℝ) * haL
    calc P * ((d : ℝ) * (⌈a⌉₊ : ℝ) + 1) * Real.log (curveSeq p d (j + 1))
        = P * (((d : ℝ) * (⌈a⌉₊ : ℝ) + 1) * Real.log (curveSeq p d (j + 1))) := by ring
      _ ≤ P * (9 * d * L) := mul_le_mul_of_nonneg_left key hprod_nonneg
      _ = 9 * d * (P * L) := by ring
      _ ≤ 9 * d * ((9 * (d : ℝ)) ^ j * Real.log (curveSeq p d 0)) :=
          mul_le_mul_of_nonneg_left ih' (by linarith)
      _ = (9 * (d : ℝ)) ^ (j + 1) * Real.log (curveSeq p d 0) := by ring

/-- Phase 2. -/
lemma phase2 (p d k l : ℕ) (hd : (400 : ℝ) ≤ d) (hpos : ∀ i, 1 ≤ Real.log (curveSeq p d i))
    (h2 : Real.log (curveSeq p d k) ≤ (d : ℝ))
    (h3 : ∀ i < l, (d : ℝ) ^ 60 < curveSeq p d (k + i)) :
    ∀ j ≤ l, Real.log (curveSeq p d (k + j)) ≤ (d : ℝ) ∧
      (∏ i ∈ Finset.range j,
          ((d : ℝ) * (⌈Real.sqrt (Real.log (curveSeq p d (k + i)) / Real.log d)⌉₊ : ℝ) + 1)) *
          Real.log (curveSeq p d (k + j)) ≤
        (9 * (d : ℝ)) ^ j * Real.log (curveSeq p d k) := by
  have hd0 : (0 : ℝ) < d := by linarith
  have hlogd : 1 ≤ Real.log d := one_le_log_of_three_le (by linarith)
  have h9 : 9 * Real.log d ≤ d := nine_log_le _ hd
  intro j
  induction j with
  | zero => intro _; simpa using h2
  | succ j ih =>
    intro hj
    have hjl : j < l := by omega
    obtain ⟨ihL, ih'⟩ := ih (by omega)
    set L := Real.log (curveSeq p d (k + j)) with hL
    have hB : (d : ℝ) ^ 60 < curveSeq p d (k + j) := h3 j hjl
    have hL60 : 60 * Real.log d < L := by
      have := Real.log_lt_log (by positivity) hB
      rwa [Real.log_pow] at this
    have hnext : Real.log (curveSeq p d (k + (j + 1))) = 3 * Real.sqrt (L * Real.log d) :=
      log_curveSeq_succ_le p d (k + j) ihL
    set b := Real.sqrt (L / Real.log d) with hb
    have hb1 : 1 ≤ b := by
      apply one_le_sqrt_of_one_le
      rw [le_div_iff₀ (by linarith)]
      linarith
    have hbL : b * Real.log (curveSeq p d (k + (j + 1))) = 3 * L := by
      rw [hnext, hb]
      have := sqrt_div_mul_sqrt_mul (x := L) (y := Real.log d) (by linarith) (by linarith)
      linear_combination 3 * this
    have hf : (d : ℝ) * (⌈b⌉₊ : ℝ) + 1 ≤ 3 * d * b := ceil_factor_le hb1 (by linarith)
    have hnextpos : 0 < Real.log (curveSeq p d (k + (j + 1))) := by
      linarith [hpos (k + (j + 1))]
    have hprod_nonneg : 0 ≤ ∏ i ∈ Finset.range j,
          ((d : ℝ) * (⌈Real.sqrt (Real.log (curveSeq p d (k + i)) / Real.log d)⌉₊ : ℝ) + 1) := by
      apply Finset.prod_nonneg
      intro i _
      exact (factor_pos hd0.le).le
    refine ⟨?_, ?_⟩
    · rw [hnext]
      have hsq : Real.sqrt (L * Real.log d) ≤ (d : ℝ) / 3 := by
        rw [Real.sqrt_le_left]
        · nlinarith
        · linarith
      linarith
    rw [Finset.prod_range_succ]
    set P := ∏ i ∈ Finset.range j,
          ((d : ℝ) * (⌈Real.sqrt (Real.log (curveSeq p d (k + i)) / Real.log d)⌉₊ : ℝ) + 1)
      with hP
    have key : ((d : ℝ) * (⌈b⌉₊ : ℝ) + 1) * Real.log (curveSeq p d (k + (j + 1))) ≤
        9 * d * L := by
      calc ((d : ℝ) * (⌈b⌉₊ : ℝ) + 1) * Real.log (curveSeq p d (k + (j + 1)))
          ≤ (3 * d * b) * Real.log (curveSeq p d (k + (j + 1))) :=
            mul_le_mul_of_nonneg_right hf hnextpos.le
        _ = 9 * d * L := by linear_combination 3 * (d : ℝ) * hbL
    calc P * ((d : ℝ) * (⌈b⌉₊ : ℝ) + 1) * Real.log (curveSeq p d (k + (j + 1)))
        = P * (((d : ℝ) * (⌈b⌉₊ : ℝ) + 1) * Real.log (curveSeq p d (k + (j + 1)))) := by ring
      _ ≤ P * (9 * d * L) := mul_le_mul_of_nonneg_left key hprod_nonneg
      _ = 9 * d * (P * L) := by ring
      _ ≤ 9 * d * ((9 * (d : ℝ)) ^ j * Real.log (curveSeq p d k)) :=
          mul_le_mul_of_nonneg_left ih' (by linarith)
      _ = (9 * (d : ℝ)) ^ (j + 1) * Real.log (curveSeq p d k) := by ring

end P2M_5e1ac228

open P2M_5e1ac228

theorem solution :
    ∃ d₀ : ℕ, ∀ d p k l : ℕ, d₀ ≤ d → d ^ 60 < p →
      (∀ i < k, (d : ℝ) < Real.log (curveSeq p d i)) →
      Real.log (curveSeq p d k) ≤ (d : ℝ) →
      (∀ i < l, (d : ℝ) ^ 60 < curveSeq p d (k + i)) →
      curveSeq p d (k + l) ≤ (d : ℝ) ^ 60 →
      (∏ i ∈ Finset.range k,
          ((d : ℝ) * (⌈Real.sqrt (Real.log (curveSeq p d i) /
            Real.log (Real.log (curveSeq p d i)))⌉₊ : ℝ) + 1)) *
        (∏ i ∈ Finset.range l,
          ((d : ℝ) * (⌈Real.sqrt (Real.log (curveSeq p d (k + i)) / Real.log d)⌉₊ : ℝ) + 1)) ≤
        (18 * (d : ℝ)) ^ (k + l) * (d : ℝ) * Real.log p := by
  refine ⟨400, ?_⟩
  intro d p k l hd hp h1 h2 h3 _h4
  have hdR : (400 : ℝ) ≤ d := by exact_mod_cast hd
  have hd0 : (0 : ℝ) < d := by linarith
  have hlogd : 1 ≤ Real.log d := one_le_log_of_three_le (by linarith)
  have hpR : (d : ℝ) ^ 60 < (p : ℝ) := by exact_mod_cast hp
  have hlogp : 60 * Real.log d < Real.log p := by
    have := Real.log_lt_log (by positivity) hpR
    rwa [Real.log_pow] at this
  have hlogp1 : 1 ≤ Real.log p := by linarith
  have hpos := one_le_log_curveSeq p d (by linarith) hlogp1
  have hA := phase1 p d k (by linarith) hpos h1 k le_rfl
  have hB := (phase2 p d k l hdR hpos h2 h3 l le_rfl).2
  set PA := ∏ i ∈ Finset.range k,
          ((d : ℝ) * (⌈Real.sqrt (Real.log (curveSeq p d i) /
            Real.log (Real.log (curveSeq p d i)))⌉₊ : ℝ) + 1) with hPA
  set PB := ∏ i ∈ Finset.range l,
          ((d : ℝ) * (⌈Real.sqrt (Real.log (curveSeq p d (k + i)) / Real.log d)⌉₊ : ℝ) + 1)
    with hPB
  have hPA0 : 0 ≤ PA := by
    apply Finset.prod_nonneg; intro i _; exact (factor_pos hd0.le).le
  have hPB0 : 0 ≤ PB := by
    apply Finset.prod_nonneg; intro i _; exact (factor_pos hd0.le).le
  have hL0 : Real.log (curveSeq p d 0) = Real.log p := by simp [curveSeq]
  rw [hL0] at hA
  have hLk := hpos k
  have hLkl := hpos (k + l)
  have hkey : PA * PB ≤ (9 * (d : ℝ)) ^ (k + l) * Real.log p := by
    calc PA * PB ≤ PA * PB * Real.log (curveSeq p d (k + l)) := by
          have : 0 ≤ PA * PB := mul_nonneg hPA0 hPB0
          nlinarith
      _ = PA * (PB * Real.log (curveSeq p d (k + l))) := by ring
      _ ≤ PA * ((9 * (d : ℝ)) ^ l * Real.log (curveSeq p d k)) :=
          mul_le_mul_of_nonneg_left hB hPA0
      _ = (9 * (d : ℝ)) ^ l * (PA * Real.log (curveSeq p d k)) := by ring
      _ ≤ (9 * (d : ℝ)) ^ l * ((9 * (d : ℝ)) ^ k * Real.log p) :=
          mul_le_mul_of_nonneg_left hA (by positivity)
      _ = (9 * (d : ℝ)) ^ (k + l) * Real.log p := by ring
  have hpow : (9 * (d : ℝ)) ^ (k + l) ≤ (18 * (d : ℝ)) ^ (k + l) :=
    pow_le_pow_left₀ (by positivity) (by linarith) _
  have hpow2 : (18 * (d : ℝ)) ^ (k + l) ≤ (18 * (d : ℝ)) ^ (k + l) * d := by
    have : 0 ≤ (18 * (d : ℝ)) ^ (k + l) := by positivity
    nlinarith
  calc PA * PB ≤ (9 * (d : ℝ)) ^ (k + l) * Real.log p := hkey
    _ ≤ (18 * (d : ℝ)) ^ (k + l) * (d : ℝ) * Real.log p := by
        apply mul_le_mul_of_nonneg_right _ (by linarith)
        linarith
