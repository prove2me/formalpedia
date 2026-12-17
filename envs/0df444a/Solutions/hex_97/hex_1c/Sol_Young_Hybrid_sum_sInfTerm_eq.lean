-- Prove2me | solution 1 for Young.Hybrid.sum_sInfTerm_eq
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-17T16:52:08.156621+00:00
-- url     : https://prove2.me/submissions/8c7d9b37-3b83-459e-9ffd-014bb13aeb4a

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
import Theorems.hex_79.hex_81.Thm_Young_Hybrid_coprime_of_mem_pairs
import Theorems.hex_5d.hex_c3.Thm_Young_Hybrid_eq_of_mul_eq
import Theorems.hex_9a.hex_80.Thm_Young_Hybrid_logRatio_comm
import Theorems.hex_ce.hex_6a.Thm_Young_Hybrid_wHat_neg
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

theorem orthCond_comm {m : ℕ} {x y : ℕ × ℕ} : orthCond m y x ↔ orthCond m x y := by
  unfold orthCond
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨?_, h2.symm⟩
    rw [← ZMod.isUnit_iff_coprime] at h1 ⊢
    rwa [← h2] at h1
  · rintro ⟨h1, h2⟩
    refine ⟨?_, h2.symm⟩
    rw [← ZMod.isUnit_iff_coprime] at h1 ⊢
    rwa [h2]



open scoped Classical in
/-- Swapping `x` and `y` conjugates a term. -/
theorem sInfTerm_comm (w : YWeight) (T : ℝ) (m : ℕ) (α : ℕ × ℕ → ℂ) (x y : ℕ × ℕ) :
    sInfTerm w T m α y x = conj (sInfTerm w T m α x y) := by
  unfold sInfTerm
  rw [logRatio_comm, wHat_neg]
  by_cases h : orthCond m x y
  · rw [if_pos (orthCond_comm.2 h), if_pos h]
    simp only [map_mul, Complex.conj_conj]
    ring
  · rw [if_neg (fun h' ↦ h (orthCond_comm.1 h')), if_neg h, _root_.map_zero]













/-! ### The congruence condition, Möbius detection and the divisor switch -/







/-! ### Assembling the moduli sum for one off-diagonal pair -/











end Young.Hybrid



open Finset MeasureTheory ArithmeticFunction
open scoped ArithmeticFunction.Moebius ComplexConjugate
open Young
open Young.Hybrid

open scoped Classical in
/-- **Diagonal plus sign symmetry**: `∑_{x,y} = ∑_x (x, x) + 2 Re O₊`. On pairs, `a₁b₂ = a₂b₁` forces
`x = y`, and the terms with `a₁b₂ < a₂b₁` are the conjugates of those with `a₁b₂ > a₂b₁`. -/
theorem solution (w : YWeight) (T N : ℝ) (m : ℕ) (α : ℕ × ℕ → ℂ) :
    ∑ x ∈ pairs N, ∑ y ∈ pairs N, sInfTerm w T m α x y =
      ∑ x ∈ pairs N, sInfTerm w T m α x x + ((2 * (offPlus w T N m α).re : ℝ) : ℂ) := by
  have split : ∀ x y : ℕ × ℕ, sInfTerm w T m α x y =
      (if x.1 * y.2 = y.1 * x.2 then sInfTerm w T m α x y else 0) +
      (if y.1 * x.2 < x.1 * y.2 then sInfTerm w T m α x y else 0) +
      (if x.1 * y.2 < y.1 * x.2 then sInfTerm w T m α x y else 0) := by
    intro x y
    rcases lt_trichotomy (x.1 * y.2) (y.1 * x.2) with h | h | h
    · simp [h, h.ne, not_lt.2 h.le]
    · simp [h]
    · simp [h, h.ne', not_lt.2 h.le]
  have hdiag : ∑ x ∈ pairs N, ∑ y ∈ pairs N,
      (if x.1 * y.2 = y.1 * x.2 then sInfTerm w T m α x y else 0) =
      ∑ x ∈ pairs N, sInfTerm w T m α x x := by
    refine sum_congr rfl fun x hx ↦ ?_
    rw [sum_eq_single x]
    · rw [if_pos rfl]
    · intro y hy hyx
      rw [if_neg]
      intro h
      exact hyx (eq_of_mul_eq (coprime_of_mem_pairs hx) (coprime_of_mem_pairs hy) h).symm
    · intro hx'; exact absurd hx hx'
  have hneg : ∑ x ∈ pairs N, ∑ y ∈ pairs N,
      (if x.1 * y.2 < y.1 * x.2 then sInfTerm w T m α x y else 0) = conj (offPlus w T N m α) := by
    unfold offPlus
    rw [sum_comm, map_sum]
    refine sum_congr rfl fun y _ ↦ ?_
    rw [map_sum]
    refine sum_congr rfl fun x _ ↦ ?_
    rw [sInfTerm_comm w T m α y x]
    split_ifs <;> simp
  rw [show ∑ x ∈ pairs N, ∑ y ∈ pairs N, sInfTerm w T m α x y = _ from
    sum_congr rfl fun x _ ↦ sum_congr rfl fun y _ ↦ split x y]
  simp only [sum_add_distrib]
  rw [hdiag, hneg, add_assoc]
  congr 1
  change offPlus w T N m α + conj (offPlus w T N m α) = _
  rw [Complex.add_conj]
