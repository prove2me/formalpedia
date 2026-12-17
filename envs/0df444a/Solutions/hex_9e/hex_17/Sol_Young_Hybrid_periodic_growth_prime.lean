-- Prove2me | solution 1 for Young.Hybrid.periodic_growth_prime
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-17T16:52:04.103171+00:00
-- url     : https://prove2.me/submissions/220dcb6a-eccc-4ad8-b007-ad41e5d119a6

/-
Copyright 2026 Rasmus Rahbek Østergaard and contributors. Licensed under the Apache License 2.0.
-/
import Definitions.hex_eb.hex_58.Def_Young_Hybrid_GammaFactor
import Definitions.hex_62.hex_ba.Def_Young_Hybrid_GammaRatio
import Definitions.hex_e5.hex_2e.Def_Young_Hybrid_LFunGrowth
import Definitions.hex_f6.hex_ea.Def_Young_Hybrid_ZSeries
import Theorems.hex_de.hex_f1.Thm_Young_Hybrid_LSeries_eq_c0_add
import Theorems.hex_c7.hex_e5.Thm_Young_Hybrid_norm_dd_term_le
import Theorems.hex_16.hex_90.Thm_Young_Hybrid_window_sum
import Mathlib

/-!
# Polynomial growth of Dirichlet series with periodic coefficients (Theorem 1.5, stage B)

Let `f : ℕ → ℂ` be `N`-periodic with `Σ_{k=1}^N f(k) = 0`. Write `S(n) = Σ_{k ≤ n} f(k)`,
`c₀ = (1/N) Σ_{j=1}^N S(j)` and `T(n) = Σ_{j ≤ n} (S(j) - c₀)`. Both `S` and `T` are periodic,
hence bounded. Summing by parts twice,
`Σ f(n) n^{-s} = c₀ + Σ_n T(n) (n^{-s} - 2(n+1)^{-s} + (n+2)^{-s})` for `Re s > 1`
(`LSeries_eq_c0_add`), and the right side is holomorphic on `Re s > -1`, where the second difference
is `≪ |s||s+1| n^{-Re s - 2}`. Hence the continuation is `≪ 1 + |s||s+1|` on `Re s ≥ -1/2`.
-/

open Finset Complex

namespace Young.Hybrid

section Periodic

variable {N : ℕ} (f : ℕ → ℂ)









variable {f}

theorem pS_add (hf : ∀ n, f (n + N) = f n) (n : ℕ) :
    pS f (n + N) = pS f n + ∑ k ∈ range N, f (k + 1) := by
  unfold pS
  rw [sum_range_add]
  congr 1
  have := window_sum (g := fun k ↦ f (k + 1)) (fun n ↦ by
    show f (n + N + 1) = f (n + 1)
    rw [show n + N + 1 = n + 1 + N by ring, hf]) n
  simpa [add_assoc] using this

theorem pS_periodic (hf : ∀ n, f (n + N) = f n) (h0 : ∑ k ∈ range N, f (k + 1) = 0) (n : ℕ) :
    pS f (n + N) = pS f n := by
  rw [pS_add hf, h0, add_zero]

theorem pT_periodic (hN : 0 < N) (hf : ∀ n, f (n + N) = f n)
    (h0 : ∑ k ∈ range N, f (k + 1) = 0) (n : ℕ) : pT f N (n + N) = pT f N n := by
  unfold pT
  rw [sum_range_add]
  have hw := window_sum (g := fun j ↦ pS f (j + 1) - pc0 f N) (fun n ↦ by
    show pS f (n + N + 1) - _ = pS f (n + 1) - _
    rw [show n + N + 1 = n + 1 + N by ring, pS_periodic hf h0]) n
  have e : ∑ k ∈ range N, (pS f (n + k + 1) - pc0 f N) = 0 := by
    have : ∑ k ∈ range N, (pS f (n + k + 1) - pc0 f N) =
        ∑ k ∈ range N, (pS f (k + 1) - pc0 f N) := by simpa [add_assoc] using hw
    rw [this, sum_sub_distrib, sum_const, card_range, nsmul_eq_mul, pc0]
    have : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
    field_simp
    ring
  rw [e, add_zero]

/-- A periodic sequence is bounded. -/
theorem exists_bound_of_periodic {g : ℕ → ℂ} (hN : 0 < N) (hg : ∀ n, g (n + N) = g n) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ n, ‖g n‖ ≤ M := by
  have hmod : ∀ q a, g (a + N * q) = g a := by
    intro q; induction q with
    | zero => simp
    | succ q ih => intro a; rw [mul_add, mul_one, ← add_assoc, hg, ih]
  refine ⟨∑ j ∈ range N, ‖g j‖, sum_nonneg fun _ _ ↦ norm_nonneg _, fun n ↦ ?_⟩
  rw [← Nat.mod_add_div n N, hmod]
  exact single_le_sum (f := fun j ↦ ‖g j‖) (fun _ _ ↦ norm_nonneg _)
    (mem_range.mpr (Nat.mod_lt n hN))

end Periodic

/-! ### The second summation by parts -/









variable {f : ℕ → ℂ}

theorem pT_zero (N : ℕ) : pT f N 0 = 0 := by simp [pT]











/-! ### The second difference is small -/







/-! ### The continuation and its growth -/



theorem differentiable_dd_term (N n : ℕ) :
    Differentiable ℂ fun z ↦ pT f N n * dd z n := by
  rcases n with _ | m
  · simp only [pT_zero, zero_mul]; exact differentiable_const 0
  · intro z
    have hc : ∀ k : ℕ, ((k + 1 : ℕ) : ℂ) ≠ 0 := fun k ↦ Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
    refine (differentiableAt_const _).mul ?_
    unfold dd npow
    refine ((differentiableAt_id.neg.const_cpow (Or.inl (hc m))).sub
      ((differentiableAt_id.neg.const_cpow (Or.inl (hc (m + 1)))).const_mul 2)).add
      (differentiableAt_id.neg.const_cpow (Or.inl (hc (m + 2))))



theorem differentiableAt_pG {N : ℕ} {MT : ℝ} (hT : ∀ n, ‖pT f N n‖ ≤ MT) {s : ℂ}
    (hs : -1 < s.re) : DifferentiableAt ℂ (pG f N) s := by
  set δ := (s.re + 1) / 2
  have hδ : 0 < δ := by simp only [δ]; linarith
  set R := ‖s‖ + 1
  set U : Set ℂ := {z | -1 + δ < z.re ∧ ‖z‖ < R}
  have hU : IsOpen U := (isOpen_lt continuous_const Complex.continuous_re).inter
    (isOpen_lt continuous_norm continuous_const)
  have hsU : s ∈ U := ⟨by simp only [δ]; linarith, by simp only [R]; linarith⟩
  have hu : Summable fun n : ℕ ↦ MT * (R * (R + 1)) * (n : ℝ) ^ (-1 - δ) :=
    (Real.summable_nat_rpow.mpr (by linarith)).mul_left _
  have hD : DifferentiableOn ℂ (fun z ↦ ∑' n, pT f N n * dd z n) U :=
    differentiableOn_tsum_of_summable_norm hu
      (fun n ↦ (differentiable_dd_term N n).differentiableOn) hU
      (fun n z hz ↦ norm_dd_term_le hT hδ hz.1.le hz.2.le n)
  exact ((differentiableOn_const _).add hD).differentiableAt (hU.mem_nhds hsU)





/-! ### Dirichlet `L`-functions -/





/-! ### The Riemann zeta function, through `η(s) = (1 - 2^{1-s}) ζ(s)` -/















end Young.Hybrid



open Finset Complex
open Young
open Young.Hybrid
variable {f : ℕ → ℂ}

/-- **Growth of Dirichlet series with periodic coefficients summing to zero**: if `f` is
`N`-periodic with `Σ_{k=1}^N f(k) = 0`, and `L` is holomorphic on `Re s > -1` and equals
`Σ f(n) n^{-s}` on `Re s > 1`, then `|L(s)| ≤ C (1 + |s|)²` on `Re s ≥ -1/2`. -/
theorem solution {N : ℕ} (hN : 0 < N) (hf : ∀ n, f (n + N) = f n)
    (h0 : ∑ k ∈ range N, f (k + 1) = 0) {W : Set ℂ} (hWo : IsOpen W) (hWc : IsPreconnected W)
    (hWU : W ⊆ {s | -1 < s.re}) {z₀ : ℂ} (hz₀ : z₀ ∈ W) (hz₀1 : 1 < z₀.re) {L : ℂ → ℂ}
    (hL : DifferentiableOn ℂ L W) (hLS : ∀ s : ℂ, 1 < s.re → L s = LSeries f s) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s ∈ W, -1 / 2 ≤ s.re → ‖L s‖ ≤ C * (1 + ‖s‖) ^ 2 := by
  obtain ⟨Mf, -, hMf⟩ := exists_bound_of_periodic hN hf
  obtain ⟨MT, hMT0, hMT⟩ := exists_bound_of_periodic hN (pT_periodic hN hf h0)
  -- `L = pG` on `W`
  have hEq : Set.EqOn L (pG f N) W := by
    have hA : AnalyticOnNhd ℂ L W := hL.analyticOnNhd hWo
    have hDG : DifferentiableOn ℂ (pG f N) W := fun z hz ↦
      (differentiableAt_pG hMT (hWU hz)).differentiableWithinAt
    have hB : AnalyticOnNhd ℂ (pG f N) W := hDG.analyticOnNhd hWo
    have hev : L =ᶠ[nhds z₀] pG f N := by
      have hV : {z : ℂ | 1 < z.re} ∈ nhds z₀ :=
        (isOpen_lt continuous_const Complex.continuous_re).mem_nhds hz₀1
      filter_upwards [hV] with z hz
      rw [hLS z hz, pG, LSeries_eq_c0_add hMf hMT hz]
    exact hA.eqOn_of_preconnected_of_eventuallyEq hB hWc hz₀ hev
  -- the bound
  set Z := ∑' n : ℕ, (n : ℝ) ^ (-1 - (1 / 4 : ℝ))
  have hZs : Summable fun n : ℕ ↦ (n : ℝ) ^ (-1 - (1 / 4 : ℝ)) :=
    Real.summable_nat_rpow.mpr (by norm_num)
  have hZ : 0 ≤ Z := tsum_nonneg fun n ↦ by positivity
  refine ⟨‖pc0 f N‖ + MT * Z, by positivity, fun s hsW hs ↦ ?_⟩
  rw [hEq hsW, pG]
  have hR := norm_dd_term_le (f := f) hMT (z := s) (δ := 1 / 4) (R := ‖s‖) (by norm_num)
    (by linarith) le_rfl
  have hsum : Summable fun n ↦ ‖pT f N n * dd s n‖ :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hR (hZs.mul_left _)
  have ht : ‖∑' n, pT f N n * dd s n‖ ≤ MT * (‖s‖ * (‖s‖ + 1)) * Z := by
    refine (norm_tsum_le_tsum_norm hsum).trans ?_
    rw [← tsum_mul_left]
    exact hsum.tsum_le_tsum hR (hZs.mul_left _)
  have hs1 : 1 ≤ (1 + ‖s‖) ^ 2 := by nlinarith [norm_nonneg s]
  have hs2 : ‖s‖ * (‖s‖ + 1) ≤ (1 + ‖s‖) ^ 2 := by nlinarith [norm_nonneg s]
  calc ‖pc0 f N + ∑' n, pT f N n * dd s n‖ ≤ ‖pc0 f N‖ + MT * (‖s‖ * (‖s‖ + 1)) * Z :=
        (norm_add_le _ _).trans (add_le_add le_rfl ht)
    _ ≤ ‖pc0 f N‖ * (1 + ‖s‖) ^ 2 + MT * (1 + ‖s‖) ^ 2 * Z := by
        gcongr
        · exact le_mul_of_one_le_right (norm_nonneg _) hs1
    _ = (‖pc0 f N‖ + MT * Z) * (1 + ‖s‖) ^ 2 := by ring
