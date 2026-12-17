-- Prove2me | solution 1 for Young.Hybrid.smoothSumInf_eq
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-17T16:57:43.811113+00:00
-- url     : https://prove2.me/submissions/ccce05db-6ab4-48c2-a01a-c2f3f1050f62

/-
Copyright 2026 Rasmus Rahbek Østergaard and contributors. Licensed under the Apache License 2.0.
-/
import Definitions.hex_20.hex_86.Def_EH_LargeSieve
import Definitions.hex_d3.hex_d8.Def_Young_Hybrid_Bootstrap
import Definitions.hex_f6.hex_9b.Def_Young_Hybrid_Characters
import Definitions.hex_39.hex_73.Def_Young_Hybrid_ConductorSplit
import Definitions.hex_24.hex_2e.Def_Young_Hybrid_Delta2
import Definitions.hex_bb.hex_fa.Def_Young_Hybrid_Discrete
import Definitions.hex_36.hex_b3.Def_Young_Hybrid_Duality
import Definitions.hex_d9.hex_51.Def_Young_Hybrid_Gaussian
import Definitions.hex_9d.hex_07.Def_Young_Hybrid_GcdParam
import Definitions.hex_2b.hex_d0.Def_Young_Hybrid_HybridSieve
import Definitions.hex_ca.hex_40.Def_Young_Hybrid_Lemma54
import Definitions.hex_12.hex_13.Def_Young_Hybrid_MonoN
import Definitions.hex_a5.hex_02.Def_Young_Hybrid_MonoQ
import Definitions.hex_e3.hex_27.Def_Young_Hybrid_Norm
import Definitions.hex_0f.hex_e8.Def_Young_Hybrid_PrimeBlock
import Definitions.hex_0d.hex_34.Def_Young_Hybrid_Reduction
import Definitions.hex_ff.hex_34.Def_Young_Hybrid_SInfty
import Definitions.hex_f1.hex_dd.Def_Young_Hybrid_SmoothWeight
import Definitions.hex_cb.hex_ee.Def_Young_Hybrid_Statement
import Definitions.hex_2a.hex_85.Def_Young_Hybrid_Trivial
import Theorems.hex_1d.hex_21.Thm_Young_Hybrid_integrable_wHat_integrand
import Theorems.hex_f3.hex_78.Thm_Young_Hybrid_sum_norm_sq_lam1
import Mathlib

/-!
# `S_∞`: orthogonality, the diagonal and the divisor switch (blueprint, Prop. 5.5, Steps 1–4)

`S_∞` is Young's smooth sum over *all* characters `ψ mod qk`. This file carries out the finite,
exact steps of the blueprint's treatment of `S_∞`.

* `wHat w T L = ∫ w(|t|/T) e^{itL} dt` (the paper's `T ŵ(TL)`), with `wHat_neg` (it is
  conjugated by `L ↦ −L`) and `norm_wHat_le` (it is at most `wHat w T 0 = ∫ w(|t|/T) dt`).
* **Step 1** (`smoothSumInf_eq`): by orthogonality,
  `S_∞ = ∑_q w(q/Q) qk ∑_{x, y} 1[(a₂b₁, qk) = 1, a₁b₂ ≡ a₂b₁ (qk)] α_x \bar α_y W(log a₁b₂ − log a₂b₁)`.
  The weight `qk/φ(qk)` cancels `φ(qk)` exactly.
* **Step 3, the diagonal (5.26)** (`smoothSumInf_diag_le`): the terms with `a₁b₂ = a₂b₁` are the
  terms `x = y`, and they contribute at most `(∑_q w(q/Q) qk) W(0) ‖α‖²`, which is `≪ Q²kT ‖α‖²`.
* **Step 4, sign symmetry** (`offDiag_eq_two_re`): the off-diagonal part is `2 Re O₊`, where `O₊`
  keeps the terms with `a₁b₂ > a₂b₁`.
* **The congruence simplifies** (`coprime_dvd_sub_iff`): with `u = g m₁`, `v = g m₂` and
  `(m₁, m₂) = 1`, the condition `(v, n) = 1 ∧ n ∣ u − v` is `(g, n) = 1 ∧ n ∣ m₁ − m₂`.
* **Möbius and the divisor switch** (`sum_moduli_eq_sum_r`): for `D = m₁ − m₂ > 0`, the sum over
  moduli `q` with `(q, g) = 1` and `qk ∣ D` becomes `∑_{d ∣ g} μ(d) ∑_{r : dkr ∣ D}` evaluated at
  `q = D/(kr)`.
-/

open Finset MeasureTheory ArithmeticFunction
open scoped ArithmeticFunction.Moebius ComplexConjugate

namespace Young.Hybrid

/-! ### The Fourier weight `W(L) = ∫ w(|t|/T) e^{itL} dt` -/





















/-! ### Step 1: orthogonality -/







open scoped Classical in
theorem smoothGP_true_eq (w : YWeight) {Q T N : ℝ} {k : ℕ} (hk : 1 ≤ k) (α : ℕ × ℕ → ℂ)
    (t : ℝ) :
    ((smoothGP w (k := k) (fun _ _ ↦ True) Q T N α t : ℝ) : ℂ) =
      ∑ q ∈ moduliW Q, ∑ x ∈ pairs N, ∑ y ∈ pairs N,
        ((w.w (q / Q) : ℂ) * ((q * k : ℕ) : ℂ) *
          (if orthCond (q * k) x y then α x * conj (α y) else 0)) *
        ((w.w (|t| / T) : ℂ) * Complex.exp ((t * logRatio x y : ℝ) * Complex.I)) := by
  unfold smoothGP
  rw [Complex.ofReal_mul, Complex.ofReal_sum, mul_sum]
  refine sum_congr rfl fun q hq ↦ ?_
  have hq1 : 1 ≤ q := (mem_Icc.1 hq).1
  have : NeZero (q * k) := ⟨by positivity⟩
  have htot : ((q * k).totient : ℂ) ≠ 0 := by
    exact_mod_cast (Nat.totient_pos.2 (by positivity)).ne'
  rw [filter_true, ← mul_sum]
  rw [Complex.ofReal_mul, Complex.ofReal_mul, sum_norm_sq_lam1]
  simp only [Finset.mul_sum]
  refine sum_congr rfl fun x _ ↦ sum_congr rfl fun y _ ↦ ?_
  unfold orthCond logRatio
  push_cast
  field_simp
  split_ifs <;> ring



/-! ### Steps 3–4: the diagonal and sign symmetry -/



















/-! ### The congruence condition, Möbius detection and the divisor switch -/







/-! ### Assembling the moduli sum for one off-diagonal pair -/











end Young.Hybrid



open Finset MeasureTheory ArithmeticFunction
open scoped ArithmeticFunction.Moebius ComplexConjugate
open Young
open Young.Hybrid

open scoped Classical in
/-- **Step 1**: `S_∞` expanded by orthogonality. The weight `qk/φ(qk)` cancels `φ(qk)`. -/
theorem solution (w : YWeight) {Q T N : ℝ} {k : ℕ} (hk : 1 ≤ k) (hT : 0 < T)
    (α : ℕ × ℕ → ℂ) :
    ((smoothSumP w (k := k) (fun _ _ ↦ True) Q T N α : ℝ) : ℂ) =
      ∑ q ∈ moduliW Q, (w.w (q / Q) : ℂ) * ((q * k : ℕ) : ℂ) *
        ∑ x ∈ pairs N, ∑ y ∈ pairs N, sInfTerm w T (q * k) α x y := by
  unfold smoothSumP
  rw [← integral_complex_ofReal]
  simp_rw [smoothGP_true_eq w hk α]
  rw [integral_finsetSum _ fun q _ ↦ integrable_finsetSum _ fun x _ ↦
    integrable_finsetSum _ fun y _ ↦ (integrable_wHat_integrand w hT _).const_mul _]
  refine sum_congr rfl fun q _ ↦ ?_
  rw [integral_finsetSum _ fun x _ ↦
    integrable_finsetSum _ fun y _ ↦ (integrable_wHat_integrand w hT _).const_mul _, mul_sum]
  refine sum_congr rfl fun x _ ↦ ?_
  rw [integral_finsetSum _ fun y _ ↦ (integrable_wHat_integrand w hT _).const_mul _, mul_sum]
  refine sum_congr rfl fun y _ ↦ ?_
  rw [integral_const_mul]
  unfold sInfTerm wHat
  split_ifs <;> ring
