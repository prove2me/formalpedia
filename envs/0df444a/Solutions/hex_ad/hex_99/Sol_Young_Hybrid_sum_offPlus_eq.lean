-- Prove2me | solution 1 for Young.Hybrid.sum_offPlus_eq
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-17T17:05:09.468136+00:00
-- url     : https://prove2.me/submissions/995e5013-3007-41c4-b2fe-a29762e37ba2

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
import Theorems.hex_49.hex_d4.Thm_Young_Hybrid_mem_pairs
import Theorems.hex_84.hex_51.Thm_Young_Hybrid_sum_moduliW_orthCond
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











/-! ### Steps 3–4: the diagonal and sign symmetry -/



















/-! ### The congruence condition, Möbius detection and the divisor switch -/







/-! ### Assembling the moduli sum for one off-diagonal pair -/











end Young.Hybrid



open Finset MeasureTheory ArithmeticFunction
open scoped ArithmeticFunction.Moebius ComplexConjugate
open Young
open Young.Hybrid

open scoped Classical in
/-- **`O₊` after Steps 1–4**: if `α` vanishes off `(ab, k) = 1` (the blueprint's first reduction, which
changes no `S_P`), then
`∑_q w(q/Q) qk O₊(qk) = ∑_{x, y : a₁b₂ > a₂b₁} α_x \bar α_y W(log(a₁b₂/a₂b₁))
  ∑_{d ∣ g} μ(d) ∑_{r : dkr ∣ D} w(D/(krQ)) (D/(kr)) k`. -/
theorem solution (w : YWeight) {Q T N : ℝ} (hQ : 0 < Q) {k : ℕ} (hk : k ≠ 0)
    (α : ℕ × ℕ → ℂ) (hα : ∀ x, ¬ Nat.Coprime (x.1 * x.2) k → α x = 0) :
    ∑ q ∈ moduliW Q, (w.w (q / Q) : ℂ) * ((q * k : ℕ) : ℂ) * offPlus w T N (q * k) α =
      ∑ x ∈ pairs N, ∑ y ∈ pairs N, if y.1 * x.2 < x.1 * y.2 then
        α x * conj (α y) * wHat w T (logRatio x y) *
          ∑ d ∈ (crossGcd x y).divisors, (μ d : ℂ) *
            ∑ r ∈ (crossDiff x y).divisors with d * k * r ∣ crossDiff x y,
              (w.w (((crossDiff x y / (k * r) : ℕ) : ℝ) / Q) : ℂ) *
                ((crossDiff x y / (k * r) * k : ℕ) : ℂ)
      else 0 := by
  unfold offPlus
  conv_lhs => simp only [mul_sum]; rw [sum_comm]
  refine sum_congr rfl fun x hx ↦ ?_
  conv_lhs => rw [sum_comm]
  refine sum_congr rfl fun y hy ↦ ?_
  obtain ⟨hx1, hx2, -⟩ := mem_pairs hx
  obtain ⟨hy1, hy2, -⟩ := mem_pairs hy
  split_ifs with huv
  · by_cases h0 : α x = 0 ∨ α y = 0
    · have : ∀ q, sInfTerm w T (q * k) α x y = 0 := fun q ↦ by
        unfold sInfTerm; rcases h0 with h | h <;> simp [h]
      rcases h0 with h | h <;> simp [this, h]
    push Not at h0
    have hxk : Nat.Coprime (x.1 * x.2) k := by_contra fun h ↦ h0.1 (hα x h)
    have hyk : Nat.Coprime (y.1 * y.2) k := by_contra fun h ↦ h0.2 (hα y h)
    have hgk : Nat.Coprime (crossGcd x y) k := by
      refine Nat.Coprime.coprime_dvd_left (Nat.gcd_dvd_left _ _) ?_
      exact Nat.Coprime.mul_left (Nat.Coprime.coprime_mul_right hxk)
        (Nat.Coprime.coprime_mul_left hyk)
    have hv : 0 < y.1 * x.2 := Nat.mul_pos hy1 hx2
    rw [← sum_moduliW_orthCond w hQ hk hv huv hgk, mul_sum]
    refine sum_congr rfl fun q _ ↦ ?_
    unfold sInfTerm
    split_ifs <;> ring
  · simp
