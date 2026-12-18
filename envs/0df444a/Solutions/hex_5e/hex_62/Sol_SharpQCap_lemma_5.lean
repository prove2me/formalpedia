-- Prove2me | solution 1 for SharpQCap.lemma_5
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-18T09:12:10.671515+00:00
-- url     : https://prove2.me/submissions/135fe57d-6bb2-455e-a715-05f0896df108
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Definitions.hex_b4.hex_b5.Def_WildeQIT_QChannel
import Definitions.hex_a1.hex_50.Def_WildeQIT_IsDensityOperator
import Definitions.hex_a3.hex_ab.Def_WildeQIT_binaryEntropy
import Definitions.hex_90.hex_ff.Def_SharpQCap_Channels
import Definitions.hex_74.hex_86.Def_SharpQCap_Codes
import Theorems.hex_3c.hex_02.Thm_SharpQCap_proposition_2

open Filter Topology

namespace SharpQCap
namespace L5R
open WildeQIT

/-! ### Binomial tail and binary entropy -/

/-- `∑_{j ≤ t} C(n, j) ≤ δ^{-t} (1-δ)^{-(n-t)}` for `0 < δ ≤ 1/2`, `t ≤ n`. -/
lemma binom_sum_le (n t : ℕ) (δ : ℝ) (h0 : 0 < δ) (h1 : δ ≤ 1 / 2) (htn : t ≤ n) :
    ∑ j ∈ Finset.range (t + 1), (n.choose j : ℝ) ≤ (δ ^ t * (1 - δ) ^ (n - t))⁻¹ := by
  have h1δ : 0 < 1 - δ := by linarith
  have hδ1δ : δ ≤ 1 - δ := by linarith
  have hP : 0 < δ ^ t * (1 - δ) ^ (n - t) := by positivity
  have hterm : ∀ j ∈ Finset.range (t + 1),
      (n.choose j : ℝ) * (δ ^ t * (1 - δ) ^ (n - t)) ≤
        (n.choose j : ℝ) * (δ ^ j * (1 - δ) ^ (n - j)) := by
    intro j hj
    have hjt : j ≤ t := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
    have e1 : δ ^ t = δ ^ j * δ ^ (t - j) := by rw [← pow_add]; congr 1; omega
    have e2 : (1 - δ) ^ (n - j) = (1 - δ) ^ (t - j) * (1 - δ) ^ (n - t) := by
      rw [← pow_add]; congr 1; omega
    rw [e1, e2]
    have : δ ^ (t - j) ≤ (1 - δ) ^ (t - j) := pow_le_pow_left₀ h0.le hδ1δ _
    have hj0 : 0 ≤ δ ^ j := pow_nonneg h0.le _
    have hn0 : 0 ≤ (1 - δ) ^ (n - t) := pow_nonneg h1δ.le _
    calc δ ^ j * δ ^ (t - j) * (1 - δ) ^ (n - t)
        ≤ δ ^ j * (1 - δ) ^ (t - j) * (1 - δ) ^ (n - t) := by gcongr
      _ = δ ^ j * ((1 - δ) ^ (t - j) * (1 - δ) ^ (n - t)) := by ring
  have hfull : ∑ j ∈ Finset.range (n + 1), (n.choose j : ℝ) * (δ ^ j * (1 - δ) ^ (n - j))
      = 1 := by
    have h := (add_pow δ (1 - δ) n).symm
    rw [show δ + (1 - δ) = 1 by ring, one_pow] at h
    exact (Finset.sum_congr rfl (fun j _ => by ring)).trans h
  have hsub : ∑ j ∈ Finset.range (t + 1), (n.choose j : ℝ) * (δ ^ j * (1 - δ) ^ (n - j)) ≤
      ∑ j ∈ Finset.range (n + 1), (n.choose j : ℝ) * (δ ^ j * (1 - δ) ^ (n - j)) := by
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro j hj
      simp only [Finset.mem_range] at hj ⊢
      omega
    · intro j _ _
      exact mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (pow_nonneg h0.le _)
        (pow_nonneg h1δ.le _))
  have hmain : (∑ j ∈ Finset.range (t + 1), (n.choose j : ℝ)) *
      (δ ^ t * (1 - δ) ^ (n - t)) ≤ 1 := by
    rw [Finset.sum_mul]
    exact ((Finset.sum_le_sum hterm).trans hsub).trans hfull.le
  calc ∑ j ∈ Finset.range (t + 1), (n.choose j : ℝ) ≤ 1 / (δ ^ t * (1 - δ) ^ (n - t)) :=
        (le_div_iff₀ hP).mpr hmain
    _ = (δ ^ t * (1 - δ) ^ (n - t))⁻¹ := one_div _

lemma one_le_binom_sum (n t : ℕ) : 1 ≤ ∑ j ∈ Finset.range (t + 1), (n.choose j : ℝ) := by
  have h := Finset.single_le_sum (f := fun j => (n.choose j : ℝ))
    (fun j _ => Nat.cast_nonneg _) (Finset.mem_range.mpr (Nat.succ_pos t))
  simpa using h

/-- `log₂ ∑_{j ≤ t} C(n, j) ≤ n h₂(t/n)` for `0 < t ≤ n/2`. -/
lemma logb_binom_le (n t : ℕ) (ht0 : 0 < t) (htn : 2 * t ≤ n) :
    Real.logb 2 (∑ j ∈ Finset.range (t + 1), (n.choose j : ℝ)) ≤
      n * binaryEntropy ((t : ℝ) / n) := by
  have hn : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have ht : (0 : ℝ) < t := by exact_mod_cast ht0
  set δ : ℝ := (t : ℝ) / n with hδ
  have hδ0 : 0 < δ := div_pos ht hn
  have hδ1 : δ ≤ 1 / 2 := by
    rw [hδ, div_le_iff₀ hn]
    have : (2 * t : ℝ) ≤ n := by exact_mod_cast htn
    linarith
  have h1δ : 0 < 1 - δ := by linarith
  have hB := binom_sum_le n t δ hδ0 hδ1 (by omega)
  have hBpos : 0 < ∑ j ∈ Finset.range (t + 1), (n.choose j : ℝ) :=
    lt_of_lt_of_le one_pos (one_le_binom_sum n t)
  have hP : 0 < δ ^ t * (1 - δ) ^ (n - t) := by positivity
  calc Real.logb 2 (∑ j ∈ Finset.range (t + 1), (n.choose j : ℝ))
      ≤ Real.logb 2 ((δ ^ t * (1 - δ) ^ (n - t))⁻¹) :=
        (Real.logb_le_logb (by norm_num) hBpos (inv_pos.mpr hP)).mpr hB
    _ = -(t * Real.logb 2 δ + ((n - t : ℕ) : ℝ) * Real.logb 2 (1 - δ)) := by
        rw [Real.logb_inv, Real.logb_mul (by positivity) (by positivity), Real.logb_pow,
          Real.logb_pow]
    _ = n * binaryEntropy δ := by
        have htd : (t : ℝ) = n * δ := by rw [hδ]; field_simp
        have hnt : ((n - t : ℕ) : ℝ) = n * (1 - δ) := by
          rw [Nat.cast_sub (by omega), htd]
          ring
        rw [hnt, htd]
        unfold binaryEntropy
        ring

lemma binaryEntropy_nonneg (p : ℝ) (h0 : 0 ≤ p) (h1 : p ≤ 1) : 0 ≤ binaryEntropy p := by
  unfold binaryEntropy
  have ha : Real.logb 2 p ≤ 0 := Real.logb_nonpos (by norm_num) h0 h1
  have hb : Real.logb 2 (1 - p) ≤ 0 := Real.logb_nonpos (by norm_num) (by linarith) (by linarith)
  nlinarith [mul_nonneg h0 (neg_nonneg.mpr ha), mul_nonneg (sub_nonneg.mpr h1) (neg_nonneg.mpr hb)]

lemma binaryEntropy_eq (p : ℝ) :
    binaryEntropy p = -(p * Real.log p) / Real.log 2 - ((1 - p) * Real.log (1 - p)) / Real.log 2 := by
  unfold binaryEntropy Real.logb
  ring

lemma binaryEntropy_continuous : Continuous binaryEntropy := by
  have h : binaryEntropy = fun p => -(p * Real.log p) / Real.log 2 -
      ((1 - p) * Real.log (1 - p)) / Real.log 2 := funext binaryEntropy_eq
  rw [h]
  have h1 := Real.continuous_mul_log
  have h2 : Continuous fun p : ℝ => (1 - p) * Real.log (1 - p) :=
    Real.continuous_mul_log.comp (continuous_const.sub continuous_id)
  exact ((h1.neg).div_const _).sub (h2.div_const _)

lemma binaryEntropy_zero : binaryEntropy 0 = 0 := by
  simp [binaryEntropy]

/-! ### The rate bound for one scheme -/

section Scheme

variable {A' B : Type} [Fintype A'] [DecidableEq A'] [Fintype B] [DecidableEq B]

lemma scheme_log_bound (N : QChannel A' B) (a C : ℝ)
    (hP : ∀ n t : ℕ, 4 * C * Real.sqrt n ≤ t → (t : ℝ) ≤ n / 2 →
      ∀ M : ℕ, ∀ S : BellScheme N n M,
        S.fidelity ≤ 2 * Real.exp (-(a * (t : ℝ) ^ 2 / n)) +
          (∑ j ∈ Finset.range (t + 1), (n.choose j : ℝ)) ^ ((1 : ℝ) / 4) *
            (min 1 ((Fintype.card B : ℝ) ^ t / M)) ^ ((1 : ℝ) / 2))
    (c : ℝ) (n t M : ℕ) (hM : 1 ≤ M) (h1 : 4 * C * Real.sqrt n ≤ t) (h2 : (t : ℝ) ≤ n / 2)
    (hfirst : 2 * Real.exp (-(a * (t : ℝ) ^ 2 / n)) ≤ (2 : ℝ) ^ (-(c * n)) / 20)
    (S : BellScheme N n M) (hF : (2 : ℝ) ^ (-(c * n)) / 10 ≤ S.fidelity) :
    Real.logb 2 M ≤ Real.logb 2 400 +
      (1 / 2) * Real.logb 2 (∑ j ∈ Finset.range (t + 1), (n.choose j : ℝ)) +
        t * Real.logb 2 (Fintype.card B) + 2 * c * n := by
  have key := hP n t h1 h2 M S
  obtain ⟨Bs, hBs⟩ : ∃ Bs, Bs = ∑ j ∈ Finset.range (t + 1), (n.choose j : ℝ) := ⟨_, rfl⟩
  obtain ⟨D, hD⟩ : ∃ D : ℝ, D = (Fintype.card B : ℝ) := ⟨_, rfl⟩
  obtain ⟨ε, hε⟩ : ∃ ε : ℝ, ε = (2 : ℝ) ^ (-(c * n)) := ⟨_, rfl⟩
  rw [← hBs, ← hD] at key
  rw [← hBs, ← hD]
  rw [← hε] at hfirst hF
  have hεpos : 0 < ε := by rw [hε]; positivity
  have hBs1 : 1 ≤ Bs := by rw [hBs]; exact one_le_binom_sum n t
  have hBs0 : 0 < Bs := by linarith
  have hD0 : 0 ≤ D := by rw [hD]; positivity
  have hM0 : (0 : ℝ) < M := by exact_mod_cast hM
  set m := min 1 (D ^ t / M) with hm
  have hm0 : 0 ≤ m := le_min zero_le_one (by positivity)
  have hX : ε / 20 ≤ Bs ^ ((1 : ℝ) / 4) * m ^ ((1 : ℝ) / 2) := by linarith
  have hsq : (ε / 20) ^ 2 ≤ (Bs ^ ((1 : ℝ) / 4) * m ^ ((1 : ℝ) / 2)) ^ 2 :=
    pow_le_pow_left₀ (by positivity) hX 2
  have ea : (Bs ^ ((1 : ℝ) / 4)) ^ 2 = Bs ^ ((1 : ℝ) / 2) := by
    rw [sq, ← Real.rpow_add hBs0]
    norm_num
  have eb : (m ^ ((1 : ℝ) / 2)) ^ 2 = m := by
    rw [← Real.sqrt_eq_rpow, Real.sq_sqrt hm0]
  rw [mul_pow, ea, eb] at hsq
  have hmle : m ≤ D ^ t / M := min_le_right _ _
  have h3 : (ε / 20) ^ 2 ≤ Bs ^ ((1 : ℝ) / 2) * (D ^ t / M) :=
    hsq.trans (mul_le_mul_of_nonneg_left hmle (by positivity))
  obtain ⟨E, hE⟩ : ∃ E : ℝ, E = (2 : ℝ) ^ (2 * c * n) := ⟨_, rfl⟩
  have hEpos : 0 < E := by rw [hE]; positivity
  have hεE : ε ^ 2 * E = 1 := by
    rw [hε, hE, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), ← Real.rpow_add (by norm_num)]
    norm_num
    ring_nf
    simp
  have h4 : (M : ℝ) ≤ 400 * Bs ^ ((1 : ℝ) / 2) * D ^ t * E := by
    have h5 : (M : ℝ) * (ε / 20) ^ 2 ≤ Bs ^ ((1 : ℝ) / 2) * D ^ t := by
      have := mul_le_mul_of_nonneg_left h3 hM0.le
      calc (M : ℝ) * (ε / 20) ^ 2 ≤ M * (Bs ^ ((1 : ℝ) / 2) * (D ^ t / M)) := this
        _ = Bs ^ ((1 : ℝ) / 2) * D ^ t := by field_simp
    calc (M : ℝ) = (M * (ε / 20) ^ 2) * 400 * E := by
          have : (M : ℝ) * (ε / 20) ^ 2 * 400 * E = M * (ε ^ 2 * E) := by ring
          rw [this, hεE, mul_one]
      _ ≤ (Bs ^ ((1 : ℝ) / 2) * D ^ t) * 400 * E := by gcongr
      _ = 400 * Bs ^ ((1 : ℝ) / 2) * D ^ t * E := by ring
  have hDt : 0 < D ^ t := by
    rcases (pow_nonneg hD0 t).lt_or_eq with h | h
    · exact h
    · exfalso
      rw [← h] at h4
      simp at h4
      linarith
  have hRpos : 0 < 400 * Bs ^ ((1 : ℝ) / 2) * D ^ t * E := by positivity
  calc Real.logb 2 M ≤ Real.logb 2 (400 * Bs ^ ((1 : ℝ) / 2) * D ^ t * E) :=
        (Real.logb_le_logb (by norm_num) hM0 hRpos).mpr h4
    _ = Real.logb 2 400 + (1 / 2) * Real.logb 2 Bs + t * Real.logb 2 D + 2 * c * n := by
        rw [Real.logb_mul (by positivity) hEpos.ne', Real.logb_mul (by positivity) hDt.ne',
          Real.logb_mul (by norm_num) (by positivity), Real.logb_rpow_eq_mul_logb_of_pos hBs0,
          Real.logb_pow, hE, Real.logb_rpow (by norm_num) (by norm_num)]

end Scheme

lemma fidelity_ge_of_error_le {A' B : Type} [Fintype A'] [DecidableEq A'] [Fintype B]
    [DecidableEq B] {N : QChannel A' B} {n M : ℕ} (S : BellScheme N n M) (lam : ℝ)
    (hlam0 : 0 ≤ lam) (h : S.error ≤ 1 - lam) : lam ≤ S.fidelity := by
  unfold BellScheme.error at h
  have h1 : 0 ≤ 1 - lam := le_trans (Real.sqrt_nonneg _) h
  by_cases hF : 1 ≤ S.fidelity
  · linarith
  · push_neg at hF
    have h2 : 1 - S.fidelity ≤ (1 - lam) ^ 2 := by
      calc 1 - S.fidelity = (Real.sqrt (1 - S.fidelity)) ^ 2 := (Real.sq_sqrt (by linarith)).symm
        _ ≤ (1 - lam) ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) h 2
    nlinarith [mul_nonneg hlam0 h1]

/-! ### Lemma 5 -/

/-- `t = ⌈θ n⌉`. -/
noncomputable def tt (θ : ℝ) (n : ℕ) : ℕ := ⌈θ * n⌉₊

/-- The bound `(1/n) log 400 + h₂(t/n)/2 + (t/n) log d + 2c`. -/
noncomputable def Rfun (θ D c : ℝ) (n : ℕ) : ℝ :=
  Real.logb 2 400 / n + binaryEntropy ((tt θ n : ℝ) / n) / 2 + ((tt θ n : ℝ) / n) * D + 2 * c

lemma first_term (a θ c : ℝ) (n : ℕ) (hθ0 : 0 < θ) (haθ : a * θ ^ 2 = 2 * Real.log 2 * c)
    (hc0 : 0 < c) (hnpos : (0 : ℝ) < n) (hn3 : 6 / c ≤ (n : ℝ)) (ha : 0 < a) :
    2 * Real.exp (-(a * (tt θ n : ℝ) ^ 2 / n)) ≤ (2 : ℝ) ^ (-(c * n)) / 20 := by
  have ht_ge : θ * n ≤ (tt θ n : ℝ) := Nat.le_ceil _
  have e1 : a * θ ^ 2 * n ≤ a * (tt θ n : ℝ) ^ 2 / n := by
    rw [le_div_iff₀ hnpos]
    have h : (θ * n) ^ 2 ≤ (tt θ n : ℝ) ^ 2 := pow_le_pow_left₀ (by positivity) ht_ge 2
    have h' : a * (θ * n) ^ 2 ≤ a * (tt θ n : ℝ) ^ 2 := mul_le_mul_of_nonneg_left h ha.le
    calc a * θ ^ 2 * n * n = a * (θ * n) ^ 2 := by ring
      _ ≤ _ := h'
  have e2 : Real.exp (-(a * (tt θ n : ℝ) ^ 2 / n)) ≤ Real.exp (-(2 * Real.log 2 * c * n)) := by
    apply Real.exp_le_exp.mpr
    have : a * θ ^ 2 * n = 2 * Real.log 2 * c * n := by rw [haθ]
    linarith
  have e3 : Real.exp (-(2 * Real.log 2 * c * n)) = ((2 : ℝ) ^ (-(c * n))) ^ 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), Real.rpow_def_of_pos (by norm_num)]
    congr 1
    push_cast
    ring
  have hcn : 6 ≤ c * n := by
    have := (div_le_iff₀ hc0).mp hn3
    linarith
  have e5 : (2 : ℝ) ^ (-(c * n)) ≤ (2 : ℝ) ^ (-(6 : ℝ)) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
  have h64 : (2 : ℝ) ^ (-(6 : ℝ)) = 1 / 64 := by
    rw [Real.rpow_neg (by norm_num)]
    norm_num
  have e4 : 40 * (2 : ℝ) ^ (-(c * n)) ≤ 1 := by
    rw [h64] at e5
    linarith
  have hεpos : 0 < (2 : ℝ) ^ (-(c * n)) := by positivity
  calc 2 * Real.exp (-(a * (tt θ n : ℝ) ^ 2 / n)) ≤ 2 * ((2 : ℝ) ^ (-(c * n))) ^ 2 := by
        rw [← e3]
        linarith
    _ ≤ (2 : ℝ) ^ (-(c * n)) / 20 := by nlinarith

section PerN

variable {A' B : Type} [Fintype A'] [DecidableEq A'] [Fintype B] [DecidableEq B]

lemma per_n (N : QChannel A' B) (a C : ℝ)
    (hP : ∀ n t : ℕ, 4 * C * Real.sqrt n ≤ t → (t : ℝ) ≤ n / 2 →
      ∀ M : ℕ, ∀ S : BellScheme N n M,
        S.fidelity ≤ 2 * Real.exp (-(a * (t : ℝ) ^ 2 / n)) +
          (∑ j ∈ Finset.range (t + 1), (n.choose j : ℝ)) ^ ((1 : ℝ) / 4) *
            (min 1 ((Fintype.card B : ℝ) ^ t / M)) ^ ((1 : ℝ) / 2))
    (ha : 0 < a) (c θ : ℝ) (lam : ℕ → ℝ) (hc0 : 0 < c) (hθ0 : 0 < θ) (hθ4 : θ ≤ 1 / 4)
    (haθ : a * θ ^ 2 = 2 * Real.log 2 * c)
    (hlam : ∀ n : ℕ, (2 : ℝ) ^ (-(c * n)) / 10 ≤ lam n) (n : ℕ)
    (hn1 : (4 * C / θ) ^ 2 ≤ (n : ℝ)) (hn2 : (4 : ℝ) ≤ n) (hn3 : 6 / c ≤ (n : ℝ))
    (hC : 0 < C) :
    Real.logb 2 (NE N n (1 - lam n)) / n ≤ Rfun θ (Real.logb 2 (Fintype.card B)) c n := by
  have hnpos : (0 : ℝ) < n := by linarith
  have hD0 : 0 ≤ Real.logb 2 (Fintype.card B : ℝ) := by
    rcases Nat.eq_zero_or_pos (Fintype.card B) with h | h
    · simp [h]
    · exact Real.logb_nonneg (by norm_num) (by exact_mod_cast h)
  have ht_ge : θ * n ≤ (tt θ n : ℝ) := Nat.le_ceil _
  have ht_lt : (tt θ n : ℝ) < θ * n + 1 := Nat.ceil_lt_add_one (by positivity)
  have hsqrt : 4 * C / θ ≤ Real.sqrt n := by
    rw [show (4 * C / θ) = Real.sqrt ((4 * C / θ) ^ 2) from
      (Real.sqrt_sq (by positivity)).symm]
    exact Real.sqrt_le_sqrt hn1
  have h1 : 4 * C * Real.sqrt n ≤ (tt θ n : ℝ) := by
    have hsn : Real.sqrt n * Real.sqrt n = n := Real.mul_self_sqrt hnpos.le
    have h4 : 4 * C ≤ θ * Real.sqrt n := by
      have := mul_le_mul_of_nonneg_left hsqrt hθ0.le
      rwa [mul_div_cancel₀ _ hθ0.ne'] at this
    have : 4 * C * Real.sqrt n ≤ θ * n := by nlinarith [Real.sqrt_nonneg (n : ℝ)]
    linarith
  have hθn : θ * n ≤ n / 4 := by nlinarith
  have h2 : (tt θ n : ℝ) ≤ n / 2 := by linarith
  have ht0 : 0 < tt θ n := Nat.ceil_pos.mpr (by positivity)
  have htn : 2 * tt θ n ≤ n := by
    have : ((2 * tt θ n : ℕ) : ℝ) ≤ n := by push_cast; linarith
    exact_mod_cast this
  have hfirst := first_term a θ c n hθ0 haθ hc0 hnpos hn3 ha
  have hR0 : 0 ≤ Rfun θ (Real.logb 2 (Fintype.card B)) c n := by
    have hb0 : 0 ≤ binaryEntropy ((tt θ n : ℝ) / n) :=
      binaryEntropy_nonneg _ (by positivity) (by rw [div_le_one hnpos]; linarith)
    have hl400 : 0 ≤ Real.logb 2 400 := Real.logb_nonneg (by norm_num) (by norm_num)
    have e1 : 0 ≤ ((tt θ n : ℝ) / n) * Real.logb 2 (Fintype.card B) :=
      mul_nonneg (by positivity) hD0
    have e2 : 0 ≤ Real.logb 2 400 / n := div_nonneg hl400 hnpos.le
    unfold Rfun
    linarith
  unfold NE
  by_cases hne : ({M : ℕ | 1 ≤ M ∧ ∃ S : BellScheme N n M, S.error ≤ 1 - lam n}).Nonempty ∧
      BddAbove {M : ℕ | 1 ≤ M ∧ ∃ S : BellScheme N n M, S.error ≤ 1 - lam n}
  · obtain ⟨hM1, S, hS⟩ := Nat.sSup_mem hne.1 hne.2
    have hlam0 : 0 ≤ lam n := le_trans (by positivity) (hlam n)
    have hF := (hlam n).trans (fidelity_ge_of_error_le S (lam n) hlam0 hS)
    have hb := scheme_log_bound N a C hP c n (tt θ n) _ hM1 h1 h2 hfirst S hF
    have hbin := logb_binom_le n (tt θ n) ht0 htn
    rw [div_le_iff₀ hnpos]
    have hstep : Real.logb 2 400 +
        (1 / 2) * Real.logb 2 (∑ j ∈ Finset.range (tt θ n + 1), (n.choose j : ℝ)) +
          (tt θ n : ℝ) * Real.logb 2 (Fintype.card B) + 2 * c * n ≤
        Real.logb 2 400 + (1 / 2) * (n * binaryEntropy ((tt θ n : ℝ) / n)) +
          (tt θ n : ℝ) * Real.logb 2 (Fintype.card B) + 2 * c * n := by linarith
    have heq : Real.logb 2 400 + (1 / 2) * (n * binaryEntropy ((tt θ n : ℝ) / n)) +
          (tt θ n : ℝ) * Real.logb 2 (Fintype.card B) + 2 * c * n =
        Rfun θ (Real.logb 2 (Fintype.card B)) c n * n := by
      unfold Rfun
      field_simp
    linarith
  · have h0 : sSup {M : ℕ | 1 ≤ M ∧ ∃ S : BellScheme N n M, S.error ≤ 1 - lam n} = 0 := by
      rcases not_and_or.mp hne with h | h
      · rw [Set.not_nonempty_iff_eq_empty.mp h]
        exact csSup_empty
      · exact Nat.sSup_of_not_bddAbove h
    rw [h0]
    simpa using hR0

end PerN

lemma Rfun_tendsto (θ D c : ℝ) (hθ0 : 0 < θ) :
    Tendsto (Rfun θ D c) atTop (𝓝 (binaryEntropy θ / 2 + θ * D + 2 * c)) := by
  have ht1 : Tendsto (fun n : ℕ => (tt θ n : ℝ) / n) atTop (𝓝 θ) := by
    have hup : Tendsto (fun n : ℕ => θ + 1 / (n : ℝ)) atTop (𝓝 θ) := by
      have := (tendsto_const_nhds (x := θ)).add tendsto_one_div_atTop_nhds_zero_nat
      simpa using this
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup ?_ ?_
    · filter_upwards [eventually_ge_atTop 1] with n hn
      have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
      rw [le_div_iff₀ hnpos]
      exact Nat.le_ceil _
    · filter_upwards [eventually_ge_atTop 1] with n hn
      have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
      have h1 : (tt θ n : ℝ) < θ * n + 1 := Nat.ceil_lt_add_one (by positivity)
      rw [div_le_iff₀ hnpos]
      have h2 : (θ + 1 / n) * n = θ * n + 1 := by field_simp
      rw [h2]
      exact h1.le
  have hlog : Tendsto (fun n : ℕ => Real.logb 2 400 / (n : ℝ)) atTop (𝓝 0) :=
    tendsto_const_div_atTop_nhds_zero_nat _
  have hbin : Tendsto (fun n : ℕ => binaryEntropy ((tt θ n : ℝ) / n) / 2) atTop
      (𝓝 (binaryEntropy θ / 2)) :=
    ((binaryEntropy_continuous.tendsto θ).comp ht1).div_const 2
  have hall := ((hlog.add hbin).add (ht1.mul_const D)).add_const (2 * c)
  rw [zero_add] at hall
  exact hall

theorem main : ∃ K : ℝ, 0 < K ∧ ∃ c₀ : ℝ, 0 < c₀ ∧
    ∀ {A' B : Type} [Fintype A'] [DecidableEq A'] [Fintype B] [DecidableEq B]
      (Mch : QChannel A' B), IsAntidegradable Mch →
      let g : ℝ → ℝ := fun c => binaryEntropy (K * Real.sqrt c) / 2 +
        K * Real.sqrt c * Real.logb 2 (Fintype.card B) + 2 * c
      (∀ c : ℝ, 0 < c → c ≤ c₀ → ∀ lam : ℕ → ℝ, (∀ n : ℕ, (2 : ℝ) ^ (-(c * n)) / 10 ≤ lam n) →
        ∀ δ : ℝ, 0 < δ → ∀ᶠ n in atTop,
          Real.logb 2 (NE Mch n (1 - lam n)) / n ≤ g c + δ) ∧
      Tendsto g (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨a, ha, C, hC, hP2⟩ := SharpQCap.proposition_2
  obtain ⟨K2, hK2⟩ : ∃ K2 : ℝ, K2 = 2 * Real.log 2 / a := ⟨_, rfl⟩
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hK2pos : 0 < K2 := by rw [hK2]; positivity
  refine ⟨Real.sqrt K2, Real.sqrt_pos.mpr hK2pos, 1 / (16 * K2), by positivity, ?_⟩
  intro A' B _ _ _ _ Mch hMch
  refine ⟨?_, ?_⟩
  · intro c hc0 hcc lam hlam δ hδ
    obtain ⟨θ, hθ⟩ : ∃ θ : ℝ, θ = Real.sqrt K2 * Real.sqrt c := ⟨_, rfl⟩
    have hθ0 : 0 < θ := by rw [hθ]; positivity
    have hθsq : θ ^ 2 = K2 * c := by
      rw [hθ, mul_pow, Real.sq_sqrt hK2pos.le, Real.sq_sqrt hc0.le]
    have hθ4 : θ ≤ 1 / 4 := by
      have : θ ^ 2 ≤ 1 / 16 := by
        rw [hθsq]
        calc K2 * c ≤ K2 * (1 / (16 * K2)) := mul_le_mul_of_nonneg_left hcc hK2pos.le
          _ = 1 / 16 := by field_simp
      nlinarith
    have haθ : a * θ ^ 2 = 2 * Real.log 2 * c := by
      rw [hθsq, hK2]
      field_simp
    have hA : ∀ᶠ n in atTop, Real.logb 2 (NE Mch n (1 - lam n)) / n ≤
        Rfun θ (Real.logb 2 (Fintype.card B)) c n := by
      filter_upwards [eventually_ge_atTop (⌈max ((4 * C / θ) ^ 2) (max 4 (6 / c))⌉₊ + 1)]
        with n hn
      have hn_ge : max ((4 * C / θ) ^ 2) (max 4 (6 / c)) ≤ (n : ℝ) := by
        have h1 := Nat.le_ceil (max ((4 * C / θ) ^ 2) (max 4 (6 / c)))
        have h2 : ((⌈max ((4 * C / θ) ^ 2) (max 4 (6 / c))⌉₊ : ℕ) : ℝ) ≤ (n : ℝ) := by
          exact_mod_cast (by omega : ⌈max ((4 * C / θ) ^ 2) (max 4 (6 / c))⌉₊ ≤ n)
        linarith
      exact per_n Mch a C (fun n t h1 h2 M S => hP2 Mch hMch n t h1 h2 M S) ha c θ lam hc0 hθ0
        hθ4 haθ hlam n (le_trans (le_max_left _ _) hn_ge)
        (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hn_ge)
        (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hn_ge) hC
    have hB := Rfun_tendsto θ (Real.logb 2 (Fintype.card B)) c hθ0
    have hlim : binaryEntropy θ / 2 + θ * Real.logb 2 (Fintype.card B) + 2 * c =
        binaryEntropy (Real.sqrt K2 * Real.sqrt c) / 2 +
          Real.sqrt K2 * Real.sqrt c * Real.logb 2 (Fintype.card B) + 2 * c := by
      rw [hθ]
    rw [hlim] at hB
    have hB' := hB.eventually (Iic_mem_nhds (lt_add_of_pos_right _ hδ))
    filter_upwards [hA, hB'] with n h1 h2
    exact h1.trans h2
  · have hcont : Continuous (fun c : ℝ => binaryEntropy (Real.sqrt K2 * Real.sqrt c) / 2 +
        Real.sqrt K2 * Real.sqrt c * Real.logb 2 (Fintype.card B) + 2 * c) := by
      have h1 : Continuous (fun c : ℝ => Real.sqrt K2 * Real.sqrt c) :=
        continuous_const.mul Real.continuous_sqrt
      exact (((binaryEntropy_continuous.comp h1).div_const _).add
        (h1.mul continuous_const)).add (continuous_const.mul continuous_id)
    have h0 := hcont.tendsto 0
    simp only [Real.sqrt_zero, mul_zero, binaryEntropy_zero, zero_div, zero_mul, add_zero]
      at h0
    exact h0.mono_left nhdsWithin_le_nhds

end L5R
end SharpQCap

open SharpQCap
open WildeQIT

/-- **Lemma 5** (rate bound for antidegradable channels at exponentially small fidelity). -/
theorem solution : ∃ K : ℝ, 0 < K ∧ ∃ c₀ : ℝ, 0 < c₀ ∧
    ∀ {A' B : Type} [Fintype A'] [DecidableEq A'] [Fintype B] [DecidableEq B]
      (Mch : QChannel A' B), IsAntidegradable Mch →
      let g : ℝ → ℝ := fun c => binaryEntropy (K * Real.sqrt c) / 2 +
        K * Real.sqrt c * Real.logb 2 (Fintype.card B) + 2 * c
      (∀ c : ℝ, 0 < c → c ≤ c₀ → ∀ lam : ℕ → ℝ, (∀ n : ℕ, (2 : ℝ) ^ (-(c * n)) / 10 ≤ lam n) →
        ∀ δ : ℝ, 0 < δ → ∀ᶠ n in atTop,
          Real.logb 2 (NE Mch n (1 - lam n)) / n ≤ g c + δ) ∧
      Tendsto g (𝓝[>] 0) (𝓝 0) :=
  L5R.main
