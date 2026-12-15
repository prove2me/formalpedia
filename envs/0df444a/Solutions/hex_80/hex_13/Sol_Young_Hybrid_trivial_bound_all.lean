-- Prove2me | solution 1 for Young.Hybrid.trivial_bound_all
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-15T18:47:03.535401+00:00
-- url     : https://prove2.me/submissions/fabd1838-6dbe-43cb-841d-2b063a49e1b4

/-
Copyright 2026 Rasmus Rahbek Østergaard and contributors. Licensed under the Apache License 2.0.
-/
import Definitions.hex_20.hex_86.Def_EH_LargeSieve
import Definitions.hex_bb.hex_fa.Def_Young_Hybrid_Discrete
import Definitions.hex_d9.hex_51.Def_Young_Hybrid_Gaussian
import Definitions.hex_2b.hex_d0.Def_Young_Hybrid_HybridSieve
import Definitions.hex_cb.hex_ee.Def_Young_Hybrid_Statement
import Definitions.hex_2a.hex_85.Def_Young_Hybrid_Trivial
import Theorems.hex_de.hex_6d.Thm_Young_Hybrid_famSum_add
import Theorems.hex_eb.hex_15.Thm_Young_Hybrid_famSum_const_mul
import Theorems.hex_15.hex_32.Thm_Young_Hybrid_famSum_mono
import Theorems.hex_53.hex_56.Thm_Young_Hybrid_hybridLargeSieve
import Theorems.hex_81.hex_96.Thm_Young_Hybrid_integrable_famSum
import Theorems.hex_49.hex_15.Thm_Young_Hybrid_integral_famSum
import Theorems.hex_49.hex_d4.Thm_Young_Hybrid_mem_pairs
import Theorems.hex_f6.hex_69.Thm_Young_Hybrid_natCast_cpow_eq
import Theorems.hex_5b.hex_94.Thm_Young_Hybrid_pairsHi_bounds
import Theorems.hex_1d.hex_c6.Thm_Young_Hybrid_pointwise_trivial
import Theorems.hex_89.hex_80.Thm_Young_Hybrid_sum_pairs_eq_sum_sum
import Theorems.hex_0b.hex_31.Thm_Young_Hybrid_sum_pairs_eq_sum_sum_prime
import Mathlib

/-!
# Young's trivial bound (1.5)

`Δ(Q, k, T, N) ≤ 6200 (1 + log N)(1 + log T)(Q²kT√N + N)` (`trivial_bound`).

Split the pairs `(a, b)` according to `b ≤ √N` or `b > √N` (then `a < √N`). In the first part,
`∑_{a,b} α_{a,b} λ(a, b) = ∑_{b ≤ √N} \bar{ψ(b)} b^{−it} ∑_{a ≤ N/b} α_{a,b} ψ(a) a^{it}`; Cauchy–Schwarz
with weights `1/b`, `b` and the hybrid large sieve (`hybridLargeSieve`) for each inner sum, of
length `N/b`, give `(∑_{b ≤ √N} 1/b) ∑_b b (Q²kT + N/b) ∑_a |α_{a,b}|²`. The second part is the same
with `a` and `b` exchanged (and `α` conjugated).
-/

open Finset MeasureTheory

namespace Young.Hybrid

variable {Q k : ℕ}

theorem famSum_sum {ι : Type*} (s : Finset ι)
    (f : ι → (q : ℕ) → DirichletCharacter ℂ q → DirichletCharacter ℂ k → ℝ) :
    famSum Q k (fun q χ θ ↦ ∑ i ∈ s, f i q χ θ) = ∑ i ∈ s, famSum Q k (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [famSum]
  | insert j s hj ih =>
    simp_rw [sum_insert hj]
    rw [famSum_add, ih]

/-- The hybrid large sieve with `n^{it}` written as `e^{i t log n}`. -/
theorem hybridLargeSieve' (hQ : 1 ≤ Q) (hk : 1 ≤ k) (N : ℕ) (c : ℕ → ℂ) {T : ℝ} (hT : 1 ≤ T) :
    famSum Q k (fun q χ θ ↦ ∫ t in -T..T,
        ‖∑ n ∈ Icc 1 N, c n * χ n * θ n * Complex.exp ((t * Real.log n : ℝ) * Complex.I)‖ ^ 2) ≤
      3100 * (1 + Real.log T) * ((Q : ℝ) ^ 2 * k * T + N) * ∑ n ∈ Icc 1 N, ‖c n‖ ^ 2 := by
  refine le_trans (le_of_eq ?_) (hybridLargeSieve hQ hk N c hT)
  unfold famSum
  refine sum_congr rfl fun q _ ↦ ?_
  congr 1
  refine sum_congr rfl fun χ _ ↦ sum_congr rfl fun θ _ ↦ ?_
  refine intervalIntegral.integral_congr fun t _ ↦ ?_
  congr 2
  refine sum_congr rfl fun n hn ↦ ?_
  rw [natCast_cpow_eq (mem_Icc.1 hn).1]



theorem sum_inv_le_one_add_log (B : ℕ) :
    ∑ b ∈ Icc 1 B, (1 / (b : ℝ)) ≤ 1 + Real.log B := by
  have := harmonic_le_one_add_log B
  simp_rw [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast] at this
  simpa only [one_div] using this





/-! ### The pointwise split -/















theorem pairsLo_bounds {N : ℝ} : ∀ p ∈ pairsLo N,
    (1 ≤ p.1 ∧ p.1 ≤ ⌊N / p.2⌋₊) ∧ (1 ≤ p.2 ∧ p.2 ≤ ⌊Real.sqrt N⌋₊) := by
  intro p hp
  unfold pairsLo at hp
  rw [mem_filter] at hp
  obtain ⟨h1, h2, h3⟩ := mem_pairs hp.1
  have hb : (0 : ℝ) < p.2 := by exact_mod_cast h2
  refine ⟨⟨h1, Nat.le_floor ?_⟩, ⟨h2, Nat.le_floor ?_⟩⟩
  · rw [le_div_iff₀ hb]; exact h3
  · exact Real.le_sqrt_of_sq_le hp.2





/-! ### The trivial bound -/

theorem setIntegral_Icc_eq_intervalIntegral {T : ℝ} (hT : 0 ≤ T) (f : ℝ → ℝ) :
    ∫ t in Set.Icc (-T) T, f t = ∫ t in -T..T, f t := by
  rw [intervalIntegral.integral_of_le (by linarith), integral_Icc_eq_integral_Ioc]











end Young.Hybrid



open Finset MeasureTheory
open Young
open Young.Hybrid
variable {Q k : ℕ}

open scoped Classical in
/-- **Young's trivial bound (1.5)**:
`Δ(Q, k, T, N) ≤ 6200 (1 + log N)(1 + log T)(Q²kT√N + N)`. -/
theorem solution {Q T N : ℝ} {k : ℕ} (hQ : 1 ≤ Q) (hk : 1 ≤ k) (hT : 1 ≤ T)
    (hN : 1 ≤ N) (α : ℕ × ℕ → ℂ) :
    youngSumAll Q k T N α ≤
      (6200 * (1 + Real.log N) * (1 + Real.log T) * (Q ^ 2 * k * T * Real.sqrt N + N)) *
        ∑ p ∈ pairs N, ‖α p‖ ^ 2 := by
  set Q' : ℕ := ⌊Q⌋₊ with hQ'
  have hQ'1 : 1 ≤ Q' := Nat.le_floor (by exact_mod_cast hQ)
  have hQ'Q : (Q' : ℝ) ≤ Q := Nat.floor_le (by linarith)
  set B : ℕ := ⌊Real.sqrt N⌋₊ with hB
  set H : ℝ := ∑ b ∈ Icc 1 B, (1 / (b : ℝ)) with hH
  set LT : ℝ := 3100 * (1 + Real.log T) with hLT
  have hH0 : 0 ≤ H := sum_nonneg fun b _ ↦ by positivity
  have hLT0 : 0 ≤ LT := by have := Real.log_nonneg hT; positivity
  set β : ℕ → ℕ → ℂ := fun b a ↦ if (a, b) ∈ pairsLo N then α (a, b) else 0 with hβ
  set γ : ℕ → ℕ → ℂ := fun a b ↦
    if (a, b) ∈ pairsHi N then (starRingEnd ℂ) (α (a, b)) else 0 with hγ
  set I1 : ℕ → (q : ℕ) → DirichletCharacter ℂ q → DirichletCharacter ℂ k → ℝ → ℝ :=
    fun b q χ θ t ↦ ‖∑ a ∈ Icc 1 ⌊N / b⌋₊, β b a * χ a * θ a * eit t a‖ ^ 2 with hI1
  set I2 : ℕ → (q : ℕ) → DirichletCharacter ℂ q → DirichletCharacter ℂ k → ℝ → ℝ :=
    fun a q χ θ t ↦ ‖∑ b ∈ Icc 1 ⌊N / a⌋₊, γ a b * χ b * θ b * eit t b‖ ^ 2 with hI2
  have cI1 : ∀ b q χ θ, Continuous (I1 b q χ θ) := by
    intro b q χ θ; simp only [hI1, eit]; fun_prop
  have cI2 : ∀ a q χ θ, Continuous (I2 a q χ θ) := by
    intro a q χ θ; simp only [hI2, eit]; fun_prop
  set G : ℝ → ℝ := fun t ↦ ∑ q ∈ moduli Q k, ∑ χ : DirichletCharacter ℂ q with χ.IsPrimitive,
    ∑ θ : DirichletCharacter ℂ k, ‖∑ p ∈ pairs N, α p * lam χ θ t p‖ ^ 2 with hG
  have cG : Continuous G := by simp only [hG, lam]; fun_prop
  set R : ℝ → ℝ := fun t ↦
    2 * H * ∑ b ∈ Icc 1 B, (b : ℝ) * famSum Q' k (fun q χ θ ↦ I1 b q χ θ t) +
      2 * H * ∑ a ∈ Icc 1 B, (a : ℝ) * famSum Q' k (fun q χ θ ↦ I2 a q χ θ t) with hR
  have cR : Continuous R := by
    simp only [hR, famSum]
    refine Continuous.add (continuous_const.mul (continuous_finsetSum _ fun b _ ↦
      continuous_const.mul (continuous_finsetSum _ fun q _ ↦ continuous_const.mul
        (continuous_finsetSum _ fun χ _ ↦ continuous_finsetSum _ fun θ _ ↦ cI1 b q χ θ))))
      (continuous_const.mul (continuous_finsetSum _ fun a _ ↦
      continuous_const.mul (continuous_finsetSum _ fun q _ ↦ continuous_const.mul
        (continuous_finsetSum _ fun χ _ ↦ continuous_finsetSum _ fun θ _ ↦ cI2 a q χ θ))))
  -- Step A: the dyadic range lies in `[−T, T]`
  have stepA : youngSumAll Q k T N α ≤ ∫ t in Set.Icc (-T) T, G t := by
    refine setIntegral_mono_set cG.integrableOn_Icc
      (Filter.Eventually.of_forall fun t ↦ by positivity) ?_
    refine Filter.Eventually.of_forall fun t ht ↦ ?_
    simp only [dyadic, Set.mem_ofPred_eq] at ht
    exact abs_le.1 ht.2
  -- Step B: pointwise
  have hGR : ∀ t, G t ≤ R t := by
    intro t
    calc G t ≤ famSum Q' k (fun q χ θ ↦ ‖∑ p ∈ pairs N, α p * lam χ θ t p‖ ^ 2) := by
          unfold famSum
          refine (sum_le_sum_of_subset_of_nonneg ?_ fun q _ _ ↦ by positivity).trans
            (sum_le_sum fun q hq ↦ ?_)
          · intro q hq
            unfold moduli at hq
            rw [mem_filter, mem_Icc] at hq ⊢
            exact ⟨hq.1, hq.2.2⟩
          · have hq1 : 1 ≤ q := (mem_Icc.1 (mem_filter.1 hq).1).1
            have hφ : (q.totient : ℝ) ≤ q := by exact_mod_cast Nat.totient_le q
            have hφ0 : (0 : ℝ) < q.totient := by exact_mod_cast Nat.totient_pos.2 hq1
            exact le_mul_of_one_le_left (by positivity) (by rw [le_div_iff₀ hφ0]; linarith)
      _ ≤ famSum Q' k (fun q χ θ ↦ 2 * H * ∑ b ∈ Icc 1 B, (b : ℝ) * I1 b q χ θ t +
            2 * H * ∑ a ∈ Icc 1 B, (a : ℝ) * I2 a q χ θ t) :=
          famSum_mono fun q χ θ ↦ pointwise_trivial χ θ t N α
      _ = R t := by
          simp only [hR]
          rw [famSum_add, famSum_const_mul, famSum_const_mul, famSum_sum, famSum_sum]
          simp_rw [famSum_const_mul]
  have stepB : ∫ t in Set.Icc (-T) T, G t ≤ ∫ t in Set.Icc (-T) T, R t :=
    setIntegral_mono_on cG.integrableOn_Icc cR.integrableOn_Icc measurableSet_Icc
      fun t _ ↦ hGR t
  -- Step C: integrate term by term and apply the hybrid large sieve
  have hyb1 : ∀ b ∈ Icc 1 B, famSum Q' k (fun q χ θ ↦ ∫ t in Set.Icc (-T) T, I1 b q χ θ t) ≤
      LT * ((Q' : ℝ) ^ 2 * k * T + ⌊N / b⌋₊) * ∑ a ∈ Icc 1 ⌊N / b⌋₊, ‖β b a‖ ^ 2 := by
    intro b _
    simp_rw [setIntegral_Icc_eq_intervalIntegral (by linarith : (0 : ℝ) ≤ T)]
    exact hybridLargeSieve' hQ'1 hk _ (β b) hT
  have hyb2 : ∀ a ∈ Icc 1 B, famSum Q' k (fun q χ θ ↦ ∫ t in Set.Icc (-T) T, I2 a q χ θ t) ≤
      LT * ((Q' : ℝ) ^ 2 * k * T + ⌊N / a⌋₊) * ∑ b ∈ Icc 1 ⌊N / a⌋₊, ‖γ a b‖ ^ 2 := by
    intro a _
    simp_rw [setIntegral_Icc_eq_intervalIntegral (by linarith : (0 : ℝ) ≤ T)]
    exact hybridLargeSieve' hQ'1 hk _ (γ a) hT
  have iI1 : ∀ b q χ θ, Integrable (I1 b q χ θ) (volume.restrict (Set.Icc (-T) T)) :=
    fun b q χ θ ↦ (cI1 b q χ θ).integrableOn_Icc
  have iI2 : ∀ a q χ θ, Integrable (I2 a q χ θ) (volume.restrict (Set.Icc (-T) T)) :=
    fun a q χ θ ↦ (cI2 a q χ θ).integrableOn_Icc
  have iF1 : ∀ b, Integrable (fun t ↦ famSum Q' k (fun q χ θ ↦ I1 b q χ θ t))
      (volume.restrict (Set.Icc (-T) T)) := fun b ↦ integrable_famSum (iI1 b)
  have iF2 : ∀ a, Integrable (fun t ↦ famSum Q' k (fun q χ θ ↦ I2 a q χ θ t))
      (volume.restrict (Set.Icc (-T) T)) := fun a ↦ integrable_famSum (iI2 a)
  have stepC : ∫ t in Set.Icc (-T) T, R t =
      2 * H * ∑ b ∈ Icc 1 B, (b : ℝ) *
          famSum Q' k (fun q χ θ ↦ ∫ t in Set.Icc (-T) T, I1 b q χ θ t) +
        2 * H * ∑ a ∈ Icc 1 B, (a : ℝ) *
          famSum Q' k (fun q χ θ ↦ ∫ t in Set.Icc (-T) T, I2 a q χ θ t) := by
    simp only [hR]
    rw [integral_add ((integrable_finsetSum _ fun b _ ↦ (iF1 b).const_mul _).const_mul _)
      ((integrable_finsetSum _ fun a _ ↦ (iF2 a).const_mul _).const_mul _),
      integral_const_mul, integral_const_mul,
      integral_finsetSum _ fun b _ ↦ (iF1 b).const_mul _,
      integral_finsetSum _ fun a _ ↦ (iF2 a).const_mul _]
    congr 2
    · refine sum_congr rfl fun b _ ↦ ?_
      rw [integral_const_mul, integral_famSum (iI1 b)]
    · refine sum_congr rfl fun a _ ↦ ?_
      rw [integral_const_mul, integral_famSum (iI2 a)]
  -- Step D: the arithmetic
  have hsqrt : (B : ℝ) ≤ Real.sqrt N := Nat.floor_le (Real.sqrt_nonneg N)
  have hb1 : ∀ b ∈ Icc 1 B, (b : ℝ) * ((Q' : ℝ) ^ 2 * k * T + ⌊N / b⌋₊) ≤
      Q ^ 2 * k * T * Real.sqrt N + N := by
    intro b hb
    have hb0 : (0 : ℝ) < b := by exact_mod_cast (mem_Icc.1 hb).1
    have hbB : (b : ℝ) ≤ B := by exact_mod_cast (mem_Icc.1 hb).2
    have h1 : (b : ℝ) * ⌊N / b⌋₊ ≤ N := by
      have := Nat.floor_le (div_nonneg (by linarith : (0 : ℝ) ≤ N) hb0.le)
      rw [le_div_iff₀ hb0] at this; linarith
    have h2 : (Q' : ℝ) ^ 2 ≤ Q ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) hQ'Q 2
    have h3 : (b : ℝ) * ((Q' : ℝ) ^ 2 * k * T) ≤ Real.sqrt N * (Q ^ 2 * k * T) := by
      have hkT : (0 : ℝ) ≤ k * T := by positivity
      have := mul_le_mul (hbB.trans hsqrt) (mul_le_mul_of_nonneg_right h2 hkT) (by positivity)
        (Real.sqrt_nonneg N)
      nlinarith
    nlinarith
  have hsumLo : ∑ b ∈ Icc 1 B, ∑ a ∈ Icc 1 ⌊N / b⌋₊, ‖β b a‖ ^ 2 =
      ∑ p ∈ pairsLo N, ‖α p‖ ^ 2 := by
    rw [sum_pairs_eq_sum_sum _ B (fun b ↦ ⌊N / b⌋₊) pairsLo_bounds]
    refine sum_congr rfl fun b _ ↦ sum_congr rfl fun a _ ↦ ?_
    simp only [hβ]; split_ifs <;> simp
  have hsumHi : ∑ a ∈ Icc 1 B, ∑ b ∈ Icc 1 ⌊N / a⌋₊, ‖γ a b‖ ^ 2 =
      ∑ p ∈ pairsHi N, ‖α p‖ ^ 2 := by
    rw [sum_pairs_eq_sum_sum_prime _ B (fun a ↦ ⌊N / a⌋₊) pairsHi_bounds]
    refine sum_congr rfl fun a _ ↦ sum_congr rfl fun b _ ↦ ?_
    simp only [hγ]; split_ifs <;> simp
  have hsumAll : ∑ p ∈ pairsLo N, ‖α p‖ ^ 2 + ∑ p ∈ pairsHi N, ‖α p‖ ^ 2 =
      ∑ p ∈ pairs N, ‖α p‖ ^ 2 := by
    unfold pairsLo pairsHi; rw [sum_filter_add_sum_filter_not]
  set Y : ℝ := Q ^ 2 * k * T * Real.sqrt N + N with hY
  have hY0 : 0 ≤ Y := by positivity
  have part1 : ∑ b ∈ Icc 1 B, (b : ℝ) *
        famSum Q' k (fun q χ θ ↦ ∫ t in Set.Icc (-T) T, I1 b q χ θ t) ≤
      LT * Y * ∑ p ∈ pairsLo N, ‖α p‖ ^ 2 := by
    rw [← hsumLo, mul_sum]
    refine sum_le_sum fun b hb ↦ ?_
    have hb0 : (0 : ℝ) ≤ b := Nat.cast_nonneg b
    calc (b : ℝ) * famSum Q' k (fun q χ θ ↦ ∫ t in Set.Icc (-T) T, I1 b q χ θ t)
        ≤ b * (LT * ((Q' : ℝ) ^ 2 * k * T + ⌊N / b⌋₊) * ∑ a ∈ Icc 1 ⌊N / b⌋₊, ‖β b a‖ ^ 2) :=
          mul_le_mul_of_nonneg_left (hyb1 b hb) hb0
      _ = LT * (b * ((Q' : ℝ) ^ 2 * k * T + ⌊N / b⌋₊)) *
            ∑ a ∈ Icc 1 ⌊N / b⌋₊, ‖β b a‖ ^ 2 := by ring
      _ ≤ LT * Y * ∑ a ∈ Icc 1 ⌊N / b⌋₊, ‖β b a‖ ^ 2 := by
          gcongr; exact hb1 b hb
  have part2 : ∑ a ∈ Icc 1 B, (a : ℝ) *
        famSum Q' k (fun q χ θ ↦ ∫ t in Set.Icc (-T) T, I2 a q χ θ t) ≤
      LT * Y * ∑ p ∈ pairsHi N, ‖α p‖ ^ 2 := by
    rw [← hsumHi, mul_sum]
    refine sum_le_sum fun a ha ↦ ?_
    have ha0 : (0 : ℝ) ≤ a := Nat.cast_nonneg a
    calc (a : ℝ) * famSum Q' k (fun q χ θ ↦ ∫ t in Set.Icc (-T) T, I2 a q χ θ t)
        ≤ a * (LT * ((Q' : ℝ) ^ 2 * k * T + ⌊N / a⌋₊) * ∑ b ∈ Icc 1 ⌊N / a⌋₊, ‖γ a b‖ ^ 2) :=
          mul_le_mul_of_nonneg_left (hyb2 a ha) ha0
      _ = LT * (a * ((Q' : ℝ) ^ 2 * k * T + ⌊N / a⌋₊)) *
            ∑ b ∈ Icc 1 ⌊N / a⌋₊, ‖γ a b‖ ^ 2 := by ring
      _ ≤ LT * Y * ∑ b ∈ Icc 1 ⌊N / a⌋₊, ‖γ a b‖ ^ 2 := by
          gcongr; exact hb1 a ha
  have hHlog : H ≤ 1 + Real.log N := by
    refine (sum_inv_le_one_add_log B).trans ?_
    rcases Nat.eq_zero_or_pos B with h0 | hpos
    · rw [h0]; simp; exact Real.log_nonneg hN
    · have hBN : (B : ℝ) ≤ N := hsqrt.trans (by
        rw [Real.sqrt_le_left (by linarith)]; nlinarith)
      have := Real.log_le_log (by exact_mod_cast hpos) hBN
      linarith
  have hS0 : 0 ≤ ∑ p ∈ pairsLo N, ‖α p‖ ^ 2 := by positivity
  have hS1 : 0 ≤ ∑ p ∈ pairsHi N, ‖α p‖ ^ 2 := by positivity
  calc youngSumAll Q k T N α ≤ ∫ t in Set.Icc (-T) T, R t := stepA.trans stepB
    _ ≤ 2 * H * (LT * Y * ∑ p ∈ pairsLo N, ‖α p‖ ^ 2) +
          2 * H * (LT * Y * ∑ p ∈ pairsHi N, ‖α p‖ ^ 2) := by
        rw [stepC]; gcongr
    _ = 2 * H * LT * Y * ∑ p ∈ pairs N, ‖α p‖ ^ 2 := by rw [← hsumAll]; ring
    _ ≤ 2 * (1 + Real.log N) * LT * Y * ∑ p ∈ pairs N, ‖α p‖ ^ 2 := by gcongr
    _ = _ := by rw [hLT, hY]; ring
