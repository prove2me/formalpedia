-- Prove2me | solution 1 for Young.Hybrid.sum_moduliW_orthCond
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-17T16:59:41.464994+00:00
-- url     : https://prove2.me/submissions/37477805-2582-45d3-b379-1434b3b359b9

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
import Theorems.hex_f2.hex_eb.Thm_Young_Hybrid_orthCond_iff
import Theorems.hex_01.hex_02.Thm_Young_Hybrid_sum_dvd_switch
import Theorems.hex_2e.hex_8b.Thm_Young_Hybrid_sum_moebius_divisors_eq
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



/-- **Möbius detection**: for `g ≠ 0`, `1[(g, q) = 1] = ∑_{d ∣ g, d ∣ q} μ(d)`. -/
theorem coprime_indicator_moebius {g : ℕ} (hg : g ≠ 0) (q : ℕ) :
    (if Nat.Coprime g q then (1 : ℂ) else 0) =
      ∑ d ∈ g.divisors with d ∣ q, (μ d : ℂ) := by
  have : g.divisors.filter (· ∣ q) = (Nat.gcd g q).divisors := by
    ext d
    simp only [mem_filter, Nat.mem_divisors, Nat.dvd_gcd_iff]
    exact ⟨fun ⟨⟨h1, _⟩, h3⟩ ↦ ⟨⟨h1, h3⟩, Nat.gcd_ne_zero_left hg⟩,
      fun ⟨⟨h1, h3⟩, _⟩ ↦ ⟨⟨h1, hg⟩, h3⟩⟩
  rw [this, sum_moebius_divisors_eq]



/-! ### Assembling the moduli sum for one off-diagonal pair -/











end Young.Hybrid



open Finset MeasureTheory ArithmeticFunction
open scoped ArithmeticFunction.Moebius ComplexConjugate
open Young
open Young.Hybrid

open scoped Classical in
/-- **Steps 2 and 4 for one pair**: the moduli sum `∑_q w(q/Q) qk 1[orthCond]` for an off-diagonal
pair `a₁b₂ > a₂b₁`, after the congruence reduction, Möbius detection of `(q, g) = 1`, and the
divisor switch `q = D/(kr)`, where `D = m₁ − m₂`:
`∑_q w(q/Q) qk 1[…] = ∑_{d ∣ g} μ(d) ∑_{r : dkr ∣ D} w(D/(krQ)) (D/(kr)) k`. -/
theorem solution (w : YWeight) {Q : ℝ} (hQ : 0 < Q) {k : ℕ} (hk : k ≠ 0)
    {x y : ℕ × ℕ} (hv : 0 < y.1 * x.2) (huv : y.1 * x.2 < x.1 * y.2)
    (hgk : Nat.Coprime (crossGcd x y) k) :
    ∑ q ∈ moduliW Q, (w.w (q / Q) : ℂ) * ((q * k : ℕ) : ℂ) *
        (if orthCond (q * k) x y then 1 else 0) =
      ∑ d ∈ (crossGcd x y).divisors, (μ d : ℂ) *
        ∑ r ∈ (crossDiff x y).divisors with d * k * r ∣ crossDiff x y,
          (w.w (((crossDiff x y / (k * r) : ℕ) : ℝ) / Q) : ℂ) *
            ((crossDiff x y / (k * r) * k : ℕ) : ℂ) := by
  unfold crossDiff crossGcd at *
  set u := x.1 * y.2
  set v := y.1 * x.2
  set g := Nat.gcd u v
  set D := u / g - v / g
  have hg : 0 < g := Nat.gcd_pos_of_pos_right _ hv
  have hD : D ≠ 0 := by
    have hu : u = g * (u / g) := (Nat.mul_div_cancel' (Nat.gcd_dvd_left u v)).symm
    have hv' : v = g * (v / g) := (Nat.mul_div_cancel' (Nat.gcd_dvd_right u v)).symm
    intro h
    have : u / g ≤ v / g := Nat.sub_eq_zero_iff_le.1 h
    have := Nat.mul_le_mul_left g this; rw [← hu, ← hv'] at this; omega
  set G : ℕ → ℂ := fun q ↦ (w.w (q / Q) : ℂ) * ((q * k : ℕ) : ℂ)
  -- the condition, and the range of `q`
  have hc : ∀ q, orthCond (q * k) x y ↔ Nat.Coprime g q ∧ q * k ∣ D := fun q ↦
    orthCond_iff hv huv hgk
  have step1 : ∑ q ∈ moduliW Q, G q * (if orthCond (q * k) x y then 1 else 0) =
      ∑ q ∈ D.divisors, G q * (if Nat.Coprime g q ∧ q * k ∣ D then 1 else 0) := by
    simp_rw [hc]
    rw [← sum_subset (inter_subset_left (s₁ := moduliW Q) (s₂ := D.divisors)),
      ← sum_subset (inter_subset_right (s₁ := moduliW Q) (s₂ := D.divisors))]
    · intro q hq hq'
      have hq0 : q ≠ 0 := Nat.pos_iff_ne_zero.1 (Nat.pos_of_mem_divisors hq)
      by_cases hin : q ∈ moduliW Q
      · exact absurd (mem_inter.2 ⟨hin, hq⟩) hq'
      unfold moduliW at hin
      rw [mem_Icc, not_and_or] at hin
      rcases hin with h1 | hlt
      · exact absurd (Nat.one_le_iff_ne_zero.2 hq0) h1
      push Not at hlt
      have h2 : 2 * Q < q := Nat.lt_of_floor_lt hlt
      have : w.w (q / Q) = 0 := by
        by_contra hw
        have := (w.supp _ hw).2
        rw [div_lt_iff₀ hQ] at this; linarith
      simp [G, this]
    · intro q hq hq'
      rw [if_neg, mul_zero]
      rintro ⟨-, h⟩
      refine hq' (mem_inter.2 ⟨hq, Nat.mem_divisors.2 ⟨(Dvd.intro k rfl).trans h, hD⟩⟩)
  have step2 : ∑ q ∈ D.divisors, G q * (if Nat.Coprime g q ∧ q * k ∣ D then 1 else 0) =
      ∑ d ∈ g.divisors, (μ d : ℂ) * ∑ q ∈ D.divisors with d ∣ q ∧ q * k ∣ D, G q := by
    have per : ∀ q, G q * (if Nat.Coprime g q ∧ q * k ∣ D then 1 else 0) =
        ∑ d ∈ g.divisors, (if d ∣ q ∧ q * k ∣ D then (μ d : ℂ) * G q else 0) := by
      intro q
      by_cases e : q * k ∣ D
      · simp only [e, and_true]
        rw [coprime_indicator_moebius hg.ne' q, sum_filter, mul_sum]
        refine sum_congr rfl fun d _ ↦ ?_
        split_ifs <;> ring
      · simp [e]
    simp_rw [per]
    rw [sum_comm]
    refine sum_congr rfl fun d _ ↦ ?_
    rw [sum_filter, mul_sum]
    refine sum_congr rfl fun q _ ↦ ?_
    split_ifs <;> simp
  show ∑ q ∈ moduliW Q, G q * (if orthCond (q * k) x y then 1 else 0) = _
  rw [step1, step2]
  refine sum_congr rfl fun d _ ↦ ?_
  rw [sum_dvd_switch hD hk G]
