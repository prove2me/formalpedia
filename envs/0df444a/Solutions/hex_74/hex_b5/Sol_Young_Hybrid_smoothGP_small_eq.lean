-- Prove2me | solution 1 for Young.Hybrid.smoothGP_small_eq
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-17T17:02:36.913382+00:00
-- url     : https://prove2.me/submissions/d4baf6bb-6361-462d-a610-d9adb5ff37fb

/-
Copyright 2026 Rasmus Rahbek Østergaard and contributors. Licensed under the Apache License 2.0.
-/
import Definitions.hex_20.hex_86.Def_EH_LargeSieve
import Definitions.hex_d3.hex_d8.Def_Young_Hybrid_Bootstrap
import Definitions.hex_fd.hex_50.Def_Young_Hybrid_CharDetect
import Definitions.hex_f6.hex_9b.Def_Young_Hybrid_Characters
import Definitions.hex_39.hex_73.Def_Young_Hybrid_ConductorSplit
import Definitions.hex_24.hex_2e.Def_Young_Hybrid_Delta2
import Definitions.hex_bb.hex_fa.Def_Young_Hybrid_Discrete
import Definitions.hex_36.hex_b3.Def_Young_Hybrid_Duality
import Definitions.hex_d9.hex_51.Def_Young_Hybrid_Gaussian
import Definitions.hex_9d.hex_07.Def_Young_Hybrid_GcdParam
import Definitions.hex_2b.hex_d0.Def_Young_Hybrid_HybridSieve
import Definitions.hex_ca.hex_40.Def_Young_Hybrid_Lemma54
import Definitions.hex_ce.hex_b9.Def_Young_Hybrid_MellinShift
import Definitions.hex_12.hex_13.Def_Young_Hybrid_MonoN
import Definitions.hex_a5.hex_02.Def_Young_Hybrid_MonoQ
import Definitions.hex_e3.hex_27.Def_Young_Hybrid_Norm
import Definitions.hex_0f.hex_e8.Def_Young_Hybrid_PrimeBlock
import Definitions.hex_87.hex_f8.Def_Young_Hybrid_Prop53Chars
import Definitions.hex_b0.hex_f8.Def_Young_Hybrid_Prop53Expand
import Definitions.hex_0d.hex_34.Def_Young_Hybrid_Reduction
import Definitions.hex_ff.hex_34.Def_Young_Hybrid_SInfty
import Definitions.hex_f1.hex_dd.Def_Young_Hybrid_SmoothWeight
import Definitions.hex_cb.hex_ee.Def_Young_Hybrid_Statement
import Definitions.hex_2a.hex_85.Def_Young_Hybrid_Trivial
import Definitions.hex_f6.hex_ea.Def_Young_Hybrid_ZSeries
import Theorems.hex_d8.hex_f9.Thm_Young_Hybrid_coprime_kPart_mul_kCompl
import Theorems.hex_c3.hex_e8.Thm_Young_Hybrid_kCompl_ne_zero
import Theorems.hex_61.hex_0d.Thm_Young_Hybrid_kPart_mul_mul_kCompl
import Theorems.hex_85.hex_e8.Thm_Young_Hybrid_kPart_pos
import Theorems.hex_f2.hex_83.Thm_Young_Hybrid_sum_small_eq
import Theorems.hex_f8.hex_97.Thm_Young_Hybrid_sum_theta_norm_sq
import Mathlib

/-!
# `S_{≤Y}` expanded (blueprint, Prop. 5.3)

`smoothGP_small_eq`: the integrand of `S_{≤Y}` as a sum over moduli `q`, primitive `χ*` mod
`q'* ∣ q'` with `q'* r_k ≤ Y`, and pairs `x, y`:
`Σ_q Σ_{χ*} Σ_{x,y} w(q/Q) (qk/φ(q')) 1[orth mod r_k k] α_x χ(x₁)\bar χ(x₂) \bar{α_y χ(y₁) \bar χ(y₂)} · w(|t|/T) e^{it log(x₁y₂/(y₁x₂))}`,
where `χ` is `χ*` lifted to level `q'`. The weight `qk/φ(qk)` and the `θ`-orthogonality factor
`φ(r_k k)` combine to `qk/φ(q')`.
-/

open Finset
open scoped ComplexConjugate

namespace Young.Hybrid



theorem totient_qk {q k : ℕ} (hq : q ≠ 0) :
    (q * k).totient = (kPart q k * k).totient * (kCompl q k).totient := by
  rw [← kPart_mul_mul_kCompl hq k, Nat.totient_mul (coprime_kPart_mul_kCompl q k)]

open scoped Classical in
theorem sum_small_char_eq (w : YWeight) {Q N Y : ℝ} {k : ℕ} (hk : 1 ≤ k) (α : ℕ × ℕ → ℂ)
    (t : ℝ) {q : ℕ} (hq : 1 ≤ q) :
    (((∑ ψ : DirichletCharacter ℂ (q * k) with (charSize ψ : ℝ) ≤ Y,
        ((q * k : ℕ) : ℝ) / ((q * k).totient : ℝ) * ‖∑ p ∈ pairs N, α p * lam1 ψ t p‖ ^ 2 : ℝ)) :
          ℂ) * (w.w (q / Q) : ℂ) =
      ∑ x ∈ primSigma (kCompl q k), ∑ u ∈ pairs N, ∑ v ∈ pairs N,
        (if ((x.1 * kPart q k : ℕ) : ℝ) ≤ Y then smallTerm w Q k α q x u v else 0) *
          Complex.exp ((t * logRatio u v : ℝ) * Complex.I) := by
  have hq0 : q ≠ 0 := by omega
  have hk0 : k ≠ 0 := by omega
  have : NeZero (kPart q k * k) := ⟨mul_ne_zero (kPart_pos q k).ne' hk0⟩
  have : NeZero (kCompl q k) := ⟨kCompl_ne_zero hq0 k⟩
  rw [sum_small_eq hq0 hk0 Y, sum_comm, Complex.ofReal_sum, sum_mul]
  refine sum_congr rfl fun x _ ↦ ?_
  by_cases hY : ((x.1 * kPart q k : ℕ) : ℝ) ≤ Y
  · simp only [if_pos hY]
    rw [← mul_sum, Complex.ofReal_mul, sum_theta_norm_sq]
    have htA : ((kPart q k * k).totient : ℂ) ≠ 0 := by
      exact_mod_cast (Nat.totient_pos.2 (Nat.pos_of_ne_zero (NeZero.ne _))).ne'
    have htB : ((kCompl q k).totient : ℂ) ≠ 0 := by
      exact_mod_cast (Nat.totient_pos.2 (Nat.pos_of_ne_zero (NeZero.ne _))).ne'
    simp only [mul_sum, sum_mul]
    refine sum_congr rfl fun u _ ↦ sum_congr rfl fun v _ ↦ ?_
    simp only [smallTerm, orthCond, logRatio]
    push_cast
    rw [totient_qk hq0]
    push_cast
    split_ifs
    · field_simp
    · simp
  · simp only [if_neg hY, zero_mul, sum_const_zero]
    simp







end Young.Hybrid



open Finset
open scoped ComplexConjugate
open Young
open Young.Hybrid

open scoped Classical in
/-- **`S_{≤Y}` expanded.** -/
theorem solution (w : YWeight) {Q T N Y : ℝ} {k : ℕ} (hk : 1 ≤ k) (α : ℕ × ℕ → ℂ)
    (t : ℝ) :
    ((smoothGP w (k := k) (fun _ ψ ↦ (charSize ψ : ℝ) ≤ Y) Q T N α t : ℝ) : ℂ) =
      ∑ q ∈ moduliW Q, ∑ x ∈ primSigma (kCompl q k), ∑ u ∈ pairs N, ∑ v ∈ pairs N,
        (if ((x.1 * kPart q k : ℕ) : ℝ) ≤ Y then smallTerm w Q k α q x u v else 0) *
          ((w.w (|t| / T) : ℂ) * Complex.exp ((t * logRatio u v : ℝ) * Complex.I)) := by
  unfold smoothGP
  rw [Complex.ofReal_mul, Complex.ofReal_sum, mul_sum]
  refine sum_congr rfl fun q hq ↦ ?_
  have hq1 : 1 ≤ q := (mem_Icc.1 hq).1
  rw [Complex.ofReal_mul, mul_comm (w.w (q / Q) : ℂ), sum_small_char_eq w hk α t hq1, mul_sum]
  refine sum_congr rfl fun x _ ↦ ?_
  rw [mul_sum]
  refine sum_congr rfl fun u _ ↦ ?_
  rw [mul_sum]
  refine sum_congr rfl fun v _ ↦ ?_
  ring
