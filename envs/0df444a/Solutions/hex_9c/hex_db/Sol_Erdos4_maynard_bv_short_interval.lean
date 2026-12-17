-- Prove2me | solution 1 for Erdos4.maynard_bv_short_interval
-- status  : ACCEPTED   (prove)
-- author  : @Meshaal Alenezi
-- created : 2026-12-17T09:49:55.783169+00:00
-- url     : https://prove2.me/submissions/94dcdd4a-a9a9-453f-b1e0-c21ce08f1588

import Mathlib
import Definitions.hex_cf.hex_7f.Def_EH_Basic
import Theorems.hex_cc.hex_fb.Thm_ElliottHalberstam_bombieriVinogradov

set_option autoImplicit false

open Finset Real
open ElliottHalberstam

/-!
# Bombieri--Vinogradov interfaces for Maynard's large-gap argument

The analytic input is the Proved platform theorem
`ElliottHalberstam.bombieriVinogradov` (theorem ID
`ccfb1676-1503-57d4-8596-6b7f417d0c43`).  The first theorem below exposes its
literal fixed-level form.  The second defines the prime-counting error of an
interval in a residue class and proves the short-interval estimate by adding
the two endpoint errors.  Real subtraction is deliberate: no truncated
natural subtraction occurs.

These are endpoint estimates.  They do not silently add Maynard's additional
`sup_{t ≤ x}` to the meaning of `ElliottHalberstam.E`.
-/

namespace Erdos4

/-- Unconditional endpoint Bombieri--Vinogradov at every level below `1/2`.
This is exactly the proved platform statement, with the level application
made explicit for downstream adapters. -/
theorem maynard_endpoint_bv {θ : ℝ} (hθ : θ < 1 / 2) :
    ElliottHalberstam.EHLevel θ :=
  ElliottHalberstam.bombieriVinogradov θ hθ

/-- The particular exponent used in Maynard's error range. -/
theorem maynard_endpoint_bv_one_fifth {A : ℝ} (hA : 0 < A) :
    ∃ C > (0 : ℝ), ∀ x : ℕ, 2 < x →
      ∑ q ∈ Finset.Icc 1 ⌊(x : ℝ) ^ (1 / 5 : ℝ)⌋₊,
          ElliottHalberstam.E x q ≤
        C * x / Real.log x ^ A := by
  exact maynard_endpoint_bv (by norm_num) A hA

/-- Error in the primes in `(x,y]` belonging to a unit residue class, with
the interval's expected main term subtracted. -/
noncomputable def apIntervalError (x y q : ℕ) : ℝ :=
  ⨆ a : (ZMod q)ˣ,
    |((ElliottHalberstam.primeCountingMod y q a : ℝ) -
        (ElliottHalberstam.primeCountingMod x q a : ℝ)) -
      (((Nat.primeCounting y : ℝ) - (Nat.primeCounting x : ℝ)) /
        (q.totient : ℝ))|

/-- Every unit-residue error in `ElliottHalberstam.E` is bounded by `E`. -/
theorem abs_primeCountingMod_sub_le_E {x q : ℕ} (hq : 1 ≤ q)
    (a : (ZMod q)ˣ) :
    |(ElliottHalberstam.primeCountingMod x q a : ℝ) -
      (Nat.primeCounting x : ℝ) / (q.totient : ℝ)| ≤
        ElliottHalberstam.E x q := by
  have : NeZero q := ⟨by omega⟩
  exact le_ciSup (f := fun a : (ZMod q)ˣ =>
    |(ElliottHalberstam.primeCountingMod x q a : ℝ) -
      (Nat.primeCounting x : ℝ) / (q.totient : ℝ)|)
    (Set.finite_range _).bddAbove a

/-- Nonnegativity of the endpoint error, including the lower bound `1 ≤ q`
needed to make `ZMod q` a nontrivial finite quotient. -/
theorem E_nonneg {x q : ℕ} (hq : 1 ≤ q) : 0 ≤ ElliottHalberstam.E x q := by
  have h := abs_primeCountingMod_sub_le_E (x := x) hq (1 : (ZMod q)ˣ)
  exact (abs_nonneg _).trans h

/-- The short-interval error is at most the sum of the two endpoint errors. -/
theorem apIntervalError_le {x y q : ℕ} (hq : 1 ≤ q) :
    apIntervalError x y q ≤ ElliottHalberstam.E x q + ElliottHalberstam.E y q := by
  have : NeZero q := ⟨by omega⟩
  apply ciSup_le
  intro a
  calc
    |((ElliottHalberstam.primeCountingMod y q a : ℝ) -
          (ElliottHalberstam.primeCountingMod x q a : ℝ)) -
        (((Nat.primeCounting y : ℝ) - (Nat.primeCounting x : ℝ)) /
          (q.totient : ℝ))| =
      |((ElliottHalberstam.primeCountingMod y q a : ℝ) -
          (Nat.primeCounting y : ℝ) / (q.totient : ℝ)) -
        ((ElliottHalberstam.primeCountingMod x q a : ℝ) -
          (Nat.primeCounting x : ℝ) / (q.totient : ℝ))| :=
      congrArg abs (by ring)
    _ ≤ |(ElliottHalberstam.primeCountingMod y q a : ℝ) -
          (Nat.primeCounting y : ℝ) / (q.totient : ℝ)| +
        |(ElliottHalberstam.primeCountingMod x q a : ℝ) -
          (Nat.primeCounting x : ℝ) / (q.totient : ℝ)| := abs_sub _ _
    _ ≤ ElliottHalberstam.E y q + ElliottHalberstam.E x q :=
      add_le_add (abs_primeCountingMod_sub_le_E hq a)
        (abs_primeCountingMod_sub_le_E hq a)
    _ = ElliottHalberstam.E x q + ElliottHalberstam.E y q := add_comm _ _

/-- Unconditional short-interval/AP remainder estimate.  The common modulus
range is the smaller endpoint range, so the second endpoint sum can be
enlarged without changing its level. -/
theorem maynard_bv_short_interval_aux {θ A : ℝ} (hθ0 : 0 ≤ θ) (hθ : θ < 1 / 2)
    (hA : 0 < A) :
    ∃ C > (0 : ℝ), ∀ x y : ℕ, 2 < x → 2 < y → x ≤ y →
      ∑ q ∈ Finset.Icc 1 ⌊(x : ℝ) ^ θ⌋₊, apIntervalError x y q ≤
        C * x / Real.log x ^ A + C * y / Real.log y ^ A := by
  obtain ⟨C, hC, hBV⟩ := maynard_endpoint_bv hθ A hA
  refine ⟨C, hC, ?_⟩
  intro x y hx hy hxy
  calc
    ∑ q ∈ Finset.Icc 1 ⌊(x : ℝ) ^ θ⌋₊, apIntervalError x y q ≤
        ∑ q ∈ Finset.Icc 1 ⌊(x : ℝ) ^ θ⌋₊,
          (ElliottHalberstam.E x q + ElliottHalberstam.E y q) := by
      apply Finset.sum_le_sum
      intro q hq
      exact apIntervalError_le (Finset.mem_Icc.mp hq).1
    _ = (∑ q ∈ Finset.Icc 1 ⌊(x : ℝ) ^ θ⌋₊, ElliottHalberstam.E x q) +
        ∑ q ∈ Finset.Icc 1 ⌊(x : ℝ) ^ θ⌋₊, ElliottHalberstam.E y q := by
      rw [Finset.sum_add_distrib]
    _ ≤ (∑ q ∈ Finset.Icc 1 ⌊(x : ℝ) ^ θ⌋₊, ElliottHalberstam.E x q) +
        ∑ q ∈ Finset.Icc 1 ⌊(y : ℝ) ^ θ⌋₊, ElliottHalberstam.E y q := by
      apply add_le_add_right
      apply Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.Icc_subset_Icc_right (Nat.floor_le_floor
          (Real.rpow_le_rpow (Nat.cast_nonneg x) (by exact_mod_cast hxy) hθ0)))
      intro q hq _hq'
      exact E_nonneg (Finset.mem_Icc.mp hq).1
    _ ≤ C * x / Real.log x ^ A + C * y / Real.log y ^ A :=
      add_le_add (hBV x hx) (hBV y hy)

end Erdos4

/-- Direct submission candidate for a new reusable short-interval BV child.
The target can use this statement verbatim, with the supremum inline; no new
`apIntervalError` definition needs to be published. -/
theorem solution {θ A : ℝ} (hθ0 : 0 ≤ θ) (hθ : θ < 1 / 2) (hA : 0 < A) :
    ∃ C > (0 : ℝ), ∀ x y : ℕ, 2 < x → 2 < y → x ≤ y →
      ∑ q ∈ Finset.Icc 1 ⌊(x : ℝ) ^ θ⌋₊,
        (⨆ a : (ZMod q)ˣ,
          |((ElliottHalberstam.primeCountingMod y q a : ℝ) -
              (ElliottHalberstam.primeCountingMod x q a : ℝ)) -
            (((Nat.primeCounting y : ℝ) - (Nat.primeCounting x : ℝ)) /
              (q.totient : ℝ))|) ≤
        C * x / Real.log x ^ A + C * y / Real.log y ^ A := by
  simpa only [Erdos4.apIntervalError] using
    Erdos4.maynard_bv_short_interval_aux hθ0 hθ hA
