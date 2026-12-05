-- Prove2me | solution 1 for RamanujanLostNotebook.PartI.entry_16_1_5
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-05T02:29:46.934094+00:00
-- url     : https://prove2.me/submissions/19a594ed-aeec-4235-aac3-8a8f5baa4c53

import Definitions.hex_c6.hex_5f.Def_RamanujanLostNotebook_PartI_shared_qPochInf
import Mathlib
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.Normed.Ring.InfiniteSum

set_option linter.all false
set_option linter.deprecated false

section
set_option autoImplicit true
set_option relaxedAutoImplicit true

/-!
# Analytic q-Pochhammer interface

The raw value is Lean-total, as are Mathlib's `tprod` and division. Source
theorems must carry the `HasProd`, nonzero, and summability facts that give
these values their intended analytic meaning.
-/

namespace RNotes

/-- The factors in `(a;q)_∞`. -/
def qPochhammerFactor (a q : ℂ) (n : ℕ) : ℂ :=
  1 - a * q ^ n

/-- Raw infinite q-Pochhammer value. This definition alone asserts no convergence. -/
noncomputable def qPochhammerInfinity (a q : ℂ) : ℂ :=
  ∏' n : ℕ, qPochhammerFactor a q n



/-- The raw `tprod` has the intended meaning at these parameters. -/
def QPochhammerConverges (a q : ℂ) : Prop :=
  HasProd (qPochhammerFactor a q) (qPochhammerInfinity a q)

/-- The product `(a;q)_∞` converges for every `a` when `‖q‖ < 1`. -/
theorem qPochhammer_converges (a q : ℂ) (hq : ‖q‖ < 1) :
    QPochhammerConverges a q := by
  have hgeom : Summable (fun n : ℕ => ‖q‖ ^ n) :=
    summable_geometric_of_lt_one (norm_nonneg q) hq
  have hnorm : Summable (fun n : ℕ => ‖-(a * q ^ n)‖) := by
    convert hgeom.mul_left ‖a‖ using 1 <;> (try rfl)
    ext n
    simp [norm_pow]
  have hprod : Multipliable (fun n : ℕ => (1 : ℂ) + -(a * q ^ n)) :=
    multipliable_one_add_of_summable hnorm
  have hfac : qPochhammerFactor a q = fun n : ℕ => (1 : ℂ) + -(a * q ^ n) := by
    funext n
    simp [qPochhammerFactor, sub_eq_add_neg]
  unfold QPochhammerConverges qPochhammerInfinity
  rw [hfac]
  exact hprod.hasProd

/-- A convergent q-Pochhammer product is nonzero when none of its factors vanish. -/
theorem qPochhammerInfinity_ne_zero (a q : ℂ) (hq : ‖q‖ < 1)
    (hf : ∀ n : ℕ, qPochhammerFactor a q n ≠ 0) :
    qPochhammerInfinity a q ≠ 0 := by
  have hgeom : Summable (fun n : ℕ => ‖q‖ ^ n) :=
    summable_geometric_of_lt_one (norm_nonneg q) hq
  have hnorm : Summable (fun n : ℕ => ‖-(a * q ^ n)‖) := by
    convert hgeom.mul_left ‖a‖ using 1 <;> (try rfl)
    ext n
    simp [norm_pow]
  have hfactor : ∀ n : ℕ, (1 : ℂ) + -(a * q ^ n) ≠ 0 := by
    intro n
    simpa [qPochhammerFactor, sub_eq_add_neg] using hf n
  simpa [qPochhammerInfinity, qPochhammerFactor, sub_eq_add_neg] using
    (tprod_one_add_ne_zero_of_summable (f := fun n : ℕ => -(a * q ^ n))
      hfactor hnorm)

/-! ## Elementary product algebra -/









end RNotes

end

section
set_option autoImplicit true
set_option relaxedAutoImplicit true

/-!
# Part I, Entry 16.1.5

Source: Andrews--Berndt, printed page 368, one-based PDF page 371,
equation (16.1.7). Candidate source item:
`AB-LN-P1-C16-ENTRY-16.01.05-P01`.
-/

namespace RNotes.PartI.Chapter16.Entry_16_1_5

open MeasureTheory RNotes



end RNotes.PartI.Chapter16.Entry_16_1_5

end

section
set_option autoImplicit true
set_option relaxedAutoImplicit true

/-!
# Basic objects for q-series formalization

Definitions used throughout *An Invitation to q-Series* (Hei-Chi Chan, 2011):
partitions, triangular and pentagonal numbers, the q-Pochhammer symbol,
finite sums, and Gaussian (q-binomial) coefficients.

These live in the root `RNotesQseries` namespace so individual
chapters (in `RNotesQseries.PartI.Ch02` etc.) can reuse them
without prefix juggling.
-/

namespace RNotesQseries

/-! ### Partitions (Ch 1) -/











/-! ### Triangular and pentagonal numbers (Ch 1, Ch 4) -/

/-- Triangular number `n (n + 1) / 2`. -/
def triangular (n : Nat) : Nat :=
  n * (n + 1) / 2

@[simp] theorem triangular_zero : triangular 0 = 0 := rfl

@[simp] theorem triangular_one : triangular 1 = 1 := by
  simp [triangular]

/-- `triangular` recursion: T(n+1) = T(n) + (n+1). -/
theorem triangular_succ (n : Nat) :
    triangular (Nat.succ n) = triangular n + Nat.succ n := by
  simpa [triangular, Nat.succ_eq_add_one, Nat.mul_comm] using Nat.triangle_succ (Nat.succ n)

/-- `triangular` doubled is n(n+1). -/
theorem two_mul_triangular (n : Nat) :
    2 * triangular n = n * (n + 1) := by
  have hchoose : Nat.choose (n + 1) 2 = triangular n := by
    rw [Nat.choose_two_right]
    simp [triangular, Nat.mul_comm]
  have hmul := Nat.add_one_mul_choose_eq n 1
  simp [Nat.choose_one_right] at hmul
  rw [hchoose] at hmul
  simpa [Nat.mul_comm] using hmul.symm

















/-! ### q-Pochhammer (Ch 1) -/

section CommRing

variable {R : Type*} [CommRing R]

/-- Finite q-Pochhammer symbol `(q; q)_n = ∏_{j=1}^n (1 - q^j)`. -/
def qPochhammer (q : R) : Nat → R
  | 0 => 1
  | Nat.succ n => qPochhammer q n * (1 - q ^ (Nat.succ n))

/-- General q-Pochhammer symbol `(a; q)_n = ∏_{k=0}^{n-1} (1 - a q^k)`. -/
def qPoch (a q : R) : Nat → R
  | 0 => 1
  | Nat.succ n => qPoch a q n * (1 - a * q ^ n)

@[simp] theorem qPochhammer_zero (q : R) : qPochhammer q 0 = 1 := rfl

@[simp] theorem qPochhammer_succ (q : R) (n : Nat) :
    qPochhammer q (Nat.succ n) = qPochhammer q n * (1 - q ^ (Nat.succ n)) := rfl

@[simp] theorem qPoch_zero (a q : R) : qPoch a q 0 = 1 := rfl

@[simp] theorem qPoch_succ (a q : R) (n : Nat) :
    qPoch a q (Nat.succ n) = qPoch a q n * (1 - a * q ^ n) := rfl

@[simp] theorem qPoch_q_eq_qPochhammer (q : R) (n : Nat) : qPoch q q n = qPochhammer q n := by
  induction n with
  | zero =>
      rfl
  | succ n ih =>
      rw [qPoch_succ, qPochhammer_succ, ih, pow_succ]
      ring

@[simp] theorem qPochhammer_one_succ (n : Nat) :
    qPochhammer (R := R) 1 (Nat.succ n) = 0 := by
  simp [qPochhammer]













end CommRing

/-! ### Finite sums (Ch 3) -/

section CommSemiring

variable {R : Type*} [CommSemiring R]

















/-! ### Gaussian (q-binomial) coefficients (Ch 3) -/







end CommSemiring

end RNotesQseries

end

section
set_option autoImplicit true
set_option relaxedAutoImplicit true

/-!
# Thin facade over the pinned public q-series dependency

Only declarations whose statements and axiom closures have been audited should
be re-exported here. Adding an alias is therefore a review action, not a
convenience import.
-/

namespace RNotes.Upstream



abbrev finiteQPoch {R : Type*} [CommRing R] (a q : R) : ℕ → R :=
  RNotesQseries.qPoch a q





theorem finiteQPoch_succ {R : Type*} [CommRing R] (a q : R) (n : ℕ) :
    finiteQPoch a q (n + 1) = finiteQPoch a q n * (1 - a * q ^ n) := by
  simpa [Nat.succ_eq_add_one] using RNotesQseries.qPoch_succ a q n

end RNotes.Upstream

end

section
set_option autoImplicit true
set_option relaxedAutoImplicit true

/-!
# Finite q-Pochhammer algebra

These identities use only the recursive finite q-Pochhammer symbol. Keeping
them below the analytic product layer lets finite certificates depend on
algebra alone.
-/

namespace RNotes

/-- The recursive finite q-Pochhammer symbol is its range product. -/
theorem finiteQPoch_eq_prod_range {R : Type*} [CommRing R]
    (a q : R) (n : ℕ) :
    Upstream.finiteQPoch a q n =
      ∏ k ∈ Finset.range n, (1 - a * q ^ k) := by
  induction n with
  | zero =>
      simp
  | succ n ih =>
      rw [Upstream.finiteQPoch_succ, ih, Finset.prod_range_succ]

/-- Shifting the parameter removes the initial factor without division. -/
theorem finiteQPoch_parameter_shift {R : Type*} [CommRing R]
    (a q : R) (n : ℕ) :
    (1 - a) * Upstream.finiteQPoch (a * q) q n =
      (1 - a * q ^ n) * Upstream.finiteQPoch a q n := by
  induction n with
  | zero =>
      simp
  | succ n ih =>
      rw [Upstream.finiteQPoch_succ, Upstream.finiteQPoch_succ]
      rw [show a * q * q ^ n = a * q ^ (n + 1) by rw [pow_succ']; ring]
      calc
        (1 - a) *
              (Upstream.finiteQPoch (a * q) q n *
                (1 - a * q ^ (n + 1))) =
            ((1 - a) * Upstream.finiteQPoch (a * q) q n) *
              (1 - a * q ^ (n + 1)) := by ring
        _ = ((1 - a * q ^ n) * Upstream.finiteQPoch a q n) *
              (1 - a * q ^ (n + 1)) := by rw [ih]
        _ = (1 - a * q ^ (n + 1)) *
              (Upstream.finiteQPoch a q n * (1 - a * q ^ n)) := by ring

/-- Finite q-Pochhammer products split at an arbitrary prefix. -/
theorem finiteQPoch_add {R : Type*} [CommRing R]
    (a q : R) (m n : ℕ) :
    Upstream.finiteQPoch a q (m + n) =
      Upstream.finiteQPoch a q m *
        Upstream.finiteQPoch (a * q ^ m) q n := by
  induction n with
  | zero =>
      simp
  | succ n ih =>
      rw [Nat.add_succ, Upstream.finiteQPoch_succ, ih,
        Upstream.finiteQPoch_succ, pow_add]
      ring







end RNotes

end

section
set_option autoImplicit true
set_option relaxedAutoImplicit true

/-!
# Finite-to-analytic q-Pochhammer bridge

The public dependency defines `(a;q)_n` recursively, while the analytic
interface defines `(a;q)_∞` as a topological infinite product. This file
identifies the recursive finite symbol with Mathlib's range product and then
uses `HasProd` to prove convergence to the analytic value.
-/

namespace RNotes

open Filter
open scoped Topology

/--
Over the complex numbers, the finite q-Pochhammer symbol is exactly the
partial product of `qPochhammerFactor`.
-/
theorem finiteQPoch_eq_qPochhammerFactor_prod (a q : ℂ) (n : ℕ) :
    Upstream.finiteQPoch a q n =
      ∏ k ∈ Finset.range n, qPochhammerFactor a q k := by
  simpa [qPochhammerFactor] using
    (finiteQPoch_eq_prod_range a q n)



/-! ## Analytic limit -/

/--
When `‖q‖ < 1`, the upstream finite symbol `(a;q)_n` converges to the raw
analytic product `(a;q)_∞`. The proof uses the explicit `HasProd` certificate,
not totalized `tprod` semantics alone.
-/
theorem tendsto_finiteQPoch_atTop (a q : ℂ) (hq : ‖q‖ < 1) :
    Tendsto (fun n : ℕ => Upstream.finiteQPoch a q n) atTop
      (𝓝 (qPochhammerInfinity a q)) := by
  have hproduct :=
    (qPochhammer_converges a q hq).tendsto_prod_nat
  simpa only [finiteQPoch_eq_qPochhammerFactor_prod] using hproduct

/--
For a fixed finite length, `(a*q^N;q)_n` tends to one as the parameter is
shifted to zero along the geometric orbit.
-/
theorem tendsto_finiteQPoch_parameter_qpow (a q : ℂ)
    (hq : ‖q‖ < 1) (n : ℕ) :
    Tendsto
      (fun N : ℕ => Upstream.finiteQPoch (a * q ^ N) q n)
      atTop (𝓝 1) := by
  rw [show
    (fun N : ℕ => Upstream.finiteQPoch (a * q ^ N) q n) =
      fun N : ℕ =>
        ∏ k ∈ Finset.range n, (1 - (a * q ^ N) * q ^ k) by
          funext N
          exact finiteQPoch_eq_prod_range (a * q ^ N) q n]
  have hprod :
      Tendsto
        (fun N : ℕ =>
          ∏ k ∈ Finset.range n, (1 - (a * q ^ N) * q ^ k))
        atTop
        (𝓝 (∏ k ∈ Finset.range n, (1 : ℂ))) := by
    apply tendsto_finset_prod (Finset.range n)
    intro k _
    have hone :
        Tendsto (fun _ : ℕ => (1 : ℂ)) atTop (𝓝 1) :=
      tendsto_const_nhds
    have hqpow := tendsto_pow_atTop_nhds_zero_of_norm_lt_one hq
    have ha :
        Tendsto (fun N : ℕ => a * q ^ N) atTop (𝓝 0) := by
      simpa using
        (tendsto_const_nhds.mul hqpow :
          Tendsto (fun N : ℕ => a * q ^ N) atTop (𝓝 (a * 0)))
    simpa using hone.sub (ha.mul_const (q ^ k))
  simpa using hprod

/-! ## Finite-prefix and infinite-tail factorization -/

/--
Splitting the analytic product after `n` factors gives the finite symbol
times the shifted infinite tail:
`(a;q)_∞ = (a;q)_n (a q^n;q)_∞`.
-/
theorem qPochhammerInfinity_eq_finite_mul_shift (a q : ℂ)
    (hq : ‖q‖ < 1) (n : ℕ) :
    qPochhammerInfinity a q =
      Upstream.finiteQPoch a q n *
        qPochhammerInfinity (a * q ^ n) q := by
  have hshifted :=
    qPochhammer_converges (a * q ^ n) q hq
  have htail :
      HasProd (fun k : ℕ => qPochhammerFactor a q (k + n))
        (qPochhammerInfinity (a * q ^ n) q) := by
    apply hshifted.congr_fun
    intro k
    simp only [qPochhammerFactor, pow_add]
    ring
  have hsplit :
      HasProd (qPochhammerFactor a q)
        ((∏ k ∈ Finset.range n, qPochhammerFactor a q k) *
          qPochhammerInfinity (a * q ^ n) q) :=
    htail.prod_range_mul
  have hvalue :=
    (qPochhammer_converges a q hq).unique hsplit
  rw [← finiteQPoch_eq_qPochhammerFactor_prod] at hvalue
  exact hvalue

/--
For `‖q‖ < 1`, an analytic q-Pochhammer product whose parameter is shifted
along `a*q^N` tends to one.  After a finite shift the parameter has norm less
than one, so the corresponding product is nonzero; finite-prefix
factorization then reduces the claim to the convergence of finite products.
-/
theorem tendsto_qPochhammerInfinity_parameter_qpow (a q : ℂ)
    (hq : ‖q‖ < 1) :
    Tendsto (fun N : ℕ => qPochhammerInfinity (a * q ^ N) q)
      atTop (𝓝 1) := by
  have hqpow : Tendsto (fun N : ℕ => a * q ^ N) atTop (𝓝 0) := by
    simpa using
      (tendsto_const_nhds.mul
        (tendsto_pow_atTop_nhds_zero_of_norm_lt_one hq) :
        Tendsto (fun N : ℕ => a * q ^ N) atTop (𝓝 (a * 0)))
  have heventually :
      ∀ᶠ N : ℕ in atTop, ‖a * q ^ N‖ < 1 :=
    (tendsto_norm.comp hqpow).eventually
      (eventually_lt_nhds (by norm_num : ‖(0 : ℂ)‖ < 1))
  obtain ⟨K, hK⟩ := heventually.exists
  have hfactors :
      ∀ n : ℕ, qPochhammerFactor (a * q ^ K) q n ≠ 0 := by
    intro n
    rw [qPochhammerFactor]
    apply sub_ne_zero.mpr
    intro hfactor
    have hnorm : ‖a * q ^ K‖ * ‖q‖ ^ n = 1 := by
      rw [← norm_pow, ← norm_mul, ← hfactor]
      simp
    have hlt : ‖a * q ^ K‖ * ‖q‖ ^ n < 1 := by
      have hqpow_le : ‖q‖ ^ n ≤ 1 :=
        pow_le_one₀ (norm_nonneg q) hq.le
      nlinarith [norm_nonneg (a * q ^ K), pow_nonneg (norm_nonneg q) n]
    exact (ne_of_lt hlt) hnorm
  have hbase :
      qPochhammerInfinity (a * q ^ K) q ≠ 0 :=
    qPochhammerInfinity_ne_zero (a * q ^ K) q hq hfactors
  have hfinite :
      Tendsto
        (fun N : ℕ => Upstream.finiteQPoch (a * q ^ K) q N)
        atTop (𝓝 (qPochhammerInfinity (a * q ^ K) q)) :=
    tendsto_finiteQPoch_atTop (a * q ^ K) q hq
  have hquotient :
      Tendsto
        (fun N : ℕ =>
          qPochhammerInfinity (a * q ^ K) q /
            Upstream.finiteQPoch (a * q ^ K) q N)
        atTop (𝓝 1) := by
    have hconstant :
        Tendsto
          (fun _ : ℕ => qPochhammerInfinity (a * q ^ K) q)
          atTop (𝓝 (qPochhammerInfinity (a * q ^ K) q)) :=
      tendsto_const_nhds
    first | exact hconstant.div hfinite hbase | (have hsimpa_aux := hconstant.div hfinite hbase; simp [hbase] at hsimpa_aux; exact hsimpa_aux) | (have hsimpa_aux := hconstant.div hfinite hbase; simp [hbase] at hsimpa_aux ⊢; exact hsimpa_aux) | simpa [hbase] using hconstant.div hfinite hbase
  rw [← Filter.tendsto_add_atTop_iff_nat K]
  apply hquotient.congr'
  filter_upwards with N
  have hfiniteNonzero :
      Upstream.finiteQPoch (a * q ^ K) q N ≠ 0 := by
    rw [finiteQPoch_eq_qPochhammerFactor_prod]
    exact Finset.prod_ne_zero_iff.mpr fun n _hn => hfactors n
  have hsplit :=
    qPochhammerInfinity_eq_finite_mul_shift (a * q ^ K) q hq N
  have hshift :
      (a * q ^ K) * q ^ N = a * q ^ (N + K) := by
    rw [pow_add]
    ring
  rw [hshift] at hsplit
  apply (div_eq_iff hfiniteNonzero).mpr
  simpa [mul_comm] using hsplit



/--
Nonvanishing of every analytic factor implies nonvanishing of every finite
q-Pochhammer prefix.
-/
theorem finiteQPoch_ne_zero_of_factors (a q : ℂ)
    (hfactors : ∀ n : ℕ, qPochhammerFactor a q n ≠ 0)
    (n : ℕ) :
    Upstream.finiteQPoch a q n ≠ 0 := by
  rw [finiteQPoch_eq_qPochhammerFactor_prod]
  exact Finset.prod_ne_zero_iff.mpr fun k _ => hfactors k



/--
If every finite q-Pochhammer prefix is nonzero, then every individual factor
is nonzero. The factor at index `n` occurs in the prefix of length `n + 1`.
-/
theorem qPochhammerFactor_ne_zero_of_finiteQPoch (a q : ℂ)
    (hfinite : ∀ n : ℕ, Upstream.finiteQPoch a q n ≠ 0)
    (n : ℕ) :
    qPochhammerFactor a q n ≠ 0 := by
  intro hfactor
  apply hfinite (n + 1)
  rw [finiteQPoch_eq_qPochhammerFactor_prod, Finset.prod_range_succ, hfactor]
  simp

/--
Finite-prefix admissibility is equivalent to nonvanishing of every analytic
q-Pochhammer factor.
-/
theorem finiteQPoch_ne_zero_iff_factors (a q : ℂ) :
    (∀ n : ℕ, Upstream.finiteQPoch a q n ≠ 0) ↔
      ∀ n : ℕ, qPochhammerFactor a q n ≠ 0 := by
  constructor
  · exact qPochhammerFactor_ne_zero_of_finiteQPoch a q
  · exact finiteQPoch_ne_zero_of_factors a q

/--
Finite-prefix admissibility is preserved when the product parameter is
shifted from `a` to `a*q`.
-/
theorem finiteQPoch_shift_ne_zero (a q : ℂ)
    (hfinite : ∀ n : ℕ, Upstream.finiteQPoch a q n ≠ 0) :
    ∀ n : ℕ, Upstream.finiteQPoch (a * q) q n ≠ 0 := by
  apply finiteQPoch_ne_zero_of_factors
  intro n
  have hfactor :=
    qPochhammerFactor_ne_zero_of_finiteQPoch a q hfinite (n + 1)
  simpa [qPochhammerFactor, pow_succ', mul_assoc] using hfactor

/--
Under `‖q‖ < 1`, finite-prefix admissibility implies that the corresponding
analytic q-Pochhammer product is nonzero.
-/
theorem qPochhammerInfinity_ne_zero_of_finiteQPoch (a q : ℂ)
    (hq : ‖q‖ < 1)
    (hfinite : ∀ n : ℕ, Upstream.finiteQPoch a q n ≠ 0) :
    qPochhammerInfinity a q ≠ 0 :=
  qPochhammerInfinity_ne_zero a q hq
    ((finiteQPoch_ne_zero_iff_factors a q).mp hfinite)

/--
When `‖q‖ < 1`, none of the factors `1 - q^(n+1)` in `(q;q)_∞`
vanishes.
-/
theorem eulerPochhammerFactor_ne_zero (q : ℂ) (hq : ‖q‖ < 1)
    (n : ℕ) :
    qPochhammerFactor q q n ≠ 0 := by
  rw [qPochhammerFactor, ← pow_succ']
  apply sub_ne_zero.mpr
  intro hpow
  have hnorm : ‖q‖ ^ (n + 1) = 1 := by
    rw [← norm_pow, ← hpow]
    simp
  have hlt : ‖q‖ ^ (n + 1) < 1 :=
    pow_lt_one₀ (norm_nonneg q) hq (Nat.succ_ne_zero n)
  exact (ne_of_lt hlt) hnorm

/-- Every finite denominator `(q;q)_n` is nonzero when `‖q‖ < 1`. -/
theorem finiteEulerPochhammer_ne_zero (q : ℂ) (hq : ‖q‖ < 1)
    (n : ℕ) :
    Upstream.finiteQPoch q q n ≠ 0 :=
  finiteQPoch_ne_zero_of_factors q q
    (eulerPochhammerFactor_ne_zero q hq) n

/-- The Euler q-Pochhammer product `(q;q)_∞` is nonzero when `‖q‖ < 1`. -/
theorem eulerPochhammerInfinity_ne_zero (q : ℂ) (hq : ‖q‖ < 1) :
    qPochhammerInfinity q q ≠ 0 :=
  qPochhammerInfinity_ne_zero q q hq
    (eulerPochhammerFactor_ne_zero q hq)

end RNotes

end

section
set_option autoImplicit true
set_option relaxedAutoImplicit true

/-!
# Analytic q-binomial theorem

This file develops the analytic series

`sum n >= 0, (a;q)_n / (q;q)_n * z^n`

from the finite q-Pochhammer interface. Convergence and denominator
nonvanishing are explicit; no totalized quotient is used as evidence that the
source expression is defined.
-/

namespace RNotes

open Filter
open scoped Topology

/-- The coefficient `(a;q)_n / (q;q)_n` in the analytic q-binomial series. -/
noncomputable def qBinomialCoefficient (a q : ℂ) (n : ℕ) : ℂ :=
  Upstream.finiteQPoch a q n / Upstream.finiteQPoch q q n

/-- A term of the analytic q-binomial series. -/
noncomputable def qBinomialTerm (a q z : ℂ) (n : ℕ) : ℂ :=
  qBinomialCoefficient a q n * z ^ n

/-- The totalized value of the analytic q-binomial series. -/
noncomputable def qBinomialSeries (a q z : ℂ) : ℂ :=
  ∑' n : ℕ, qBinomialTerm a q z n

@[simp] theorem qBinomialCoefficient_zero (a q : ℂ) :
    qBinomialCoefficient a q 0 = 1 := by
  simp [qBinomialCoefficient]

@[simp] theorem qBinomialTerm_zero (a q z : ℂ) :
    qBinomialTerm a q z 0 = 1 := by
  simp [qBinomialTerm]

/--
For `‖q‖ < 1`, q-binomial coefficients converge to the quotient of the two
analytic q-Pochhammer products.
-/
theorem tendsto_qBinomialCoefficient (a q : ℂ) (hq : ‖q‖ < 1) :
    Tendsto (qBinomialCoefficient a q) atTop
      (𝓝 (qPochhammerInfinity a q / qPochhammerInfinity q q)) := by
  exact
    (tendsto_finiteQPoch_atTop a q hq).div
      (tendsto_finiteQPoch_atTop q q hq)
      (eulerPochhammerInfinity_ne_zero q hq)

/-- The q-binomial coefficients are uniformly bounded when `‖q‖ < 1`. -/
theorem exists_qBinomialCoefficient_norm_bound (a q : ℂ) (hq : ‖q‖ < 1) :
    ∃ C : ℝ, ∀ n : ℕ, ‖qBinomialCoefficient a q n‖ ≤ C := by
  obtain ⟨C, hC⟩ :=
    (Metric.isBounded_range_of_tendsto
      (qBinomialCoefficient a q)
      (tendsto_qBinomialCoefficient a q hq)).exists_norm_le
  exact ⟨C, fun n => hC _ ⟨n, rfl⟩⟩

/-- The analytic q-binomial series is absolutely summable for `‖z‖ < 1`. -/
theorem qBinomialSeries_summable (a q z : ℂ)
    (hq : ‖q‖ < 1) (hz : ‖z‖ < 1) :
    Summable (qBinomialTerm a q z) := by
  obtain ⟨C, hC⟩ := exists_qBinomialCoefficient_norm_bound a q hq
  have hgeom : Summable (fun n : ℕ => C * ‖z‖ ^ n) :=
    (summable_geometric_of_lt_one (norm_nonneg z) hz).mul_left C
  refine hgeom.of_norm_bounded ?_
  intro n
  rw [qBinomialTerm, norm_mul, norm_pow]
  exact mul_le_mul_of_nonneg_right (hC n)
    (pow_nonneg (norm_nonneg z) n)

/-- The q-binomial series converges absolutely on `‖z‖ < 1`.  This
norm-valued form is the interface needed when two q-binomial expansions are
multiplied and their Cauchy product is reindexed. -/
theorem qBinomialSeries_norm_summable (a q z : ℂ)
    (hq : ‖q‖ < 1) (hz : ‖z‖ < 1) :
    Summable (fun n : ℕ => ‖qBinomialTerm a q z n‖) := by
  obtain ⟨C, hC⟩ := exists_qBinomialCoefficient_norm_bound a q hq
  have hgeom : Summable (fun n : ℕ => C * ‖z‖ ^ n) :=
    (summable_geometric_of_lt_one (norm_nonneg z) hz).mul_left C
  apply Summable.of_nonneg_of_le (fun n => norm_nonneg _) _ hgeom
  intro n
  rw [qBinomialTerm, norm_mul, norm_pow]
  exact mul_le_mul_of_nonneg_right (hC n)
    (pow_nonneg (norm_nonneg z) n)

/--
The coefficient recurrence underlying the analytic q-binomial functional
equation.
-/
theorem one_sub_qpow_mul_qBinomialCoefficient_succ
    (a q : ℂ) (hq : ‖q‖ < 1) (n : ℕ) :
    (1 - q ^ (n + 1)) * qBinomialCoefficient a q (n + 1) =
      (1 - a * q ^ n) * qBinomialCoefficient a q n := by
  have hqn := finiteEulerPochhammer_ne_zero q hq n
  have hfactor : 1 - q ^ (n + 1) ≠ 0 := by
    simpa [qPochhammerFactor, ← pow_succ'] using
      eulerPochhammerFactor_ne_zero q hq n
  rw [qBinomialCoefficient, qBinomialCoefficient,
    Upstream.finiteQPoch_succ, Upstream.finiteQPoch_succ]
  rw [show q * q ^ n = q ^ (n + 1) by rw [pow_succ']]
  field_simp [hqn, hfactor]



/-! ## Functional equation and iteration -/

/--
The analytic q-binomial series satisfies
`(1-z) F(z) = (1-a*z) F(q*z)`.
-/
theorem qBinomialSeries_functional (a q z : ℂ)
    (hq : ‖q‖ < 1) (hz : ‖z‖ < 1) :
    (1 - z) * qBinomialSeries a q z =
      (1 - a * z) * qBinomialSeries a q (q * z) := by
  have hqz : ‖q * z‖ < 1 := by
    rw [norm_mul]
    nlinarith [norm_nonneg q, norm_nonneg z]
  have hsz := qBinomialSeries_summable a q z hq hz
  have hsqz := qBinomialSeries_summable a q (q * z) hq hqz
  let leftTerm : ℕ → ℂ := fun n =>
    qBinomialTerm a q z n - qBinomialTerm a q (q * z) n
  let rightTerm : ℕ → ℂ := fun n =>
    z * qBinomialTerm a q z n -
      (a * z) * qBinomialTerm a q (q * z) n
  have hleft : Summable leftTerm := hsz.sub hsqz
  have hterm (n : ℕ) : leftTerm (n + 1) = rightTerm n := by
    have hrec :=
      one_sub_qpow_mul_qBinomialCoefficient_succ a q hq n
    simp only [leftTerm, rightTerm, qBinomialTerm, mul_pow]
    rw [pow_succ]
    linear_combination z ^ (n + 1) * hrec
  have hseries :
      qBinomialSeries a q z - qBinomialSeries a q (q * z) =
        z * qBinomialSeries a q z -
          (a * z) * qBinomialSeries a q (q * z) := by
    calc
      qBinomialSeries a q z - qBinomialSeries a q (q * z) =
          ∑' n : ℕ, leftTerm n := by
            rw [qBinomialSeries, qBinomialSeries]
            exact (hsz.tsum_sub hsqz).symm
      _ = leftTerm 0 + ∑' n : ℕ, leftTerm (n + 1) :=
        hleft.tsum_eq_zero_add
      _ = ∑' n : ℕ, leftTerm (n + 1) := by
        simp [leftTerm]
      _ = ∑' n : ℕ, rightTerm n := tsum_congr hterm
      _ = z * qBinomialSeries a q z -
          (a * z) * qBinomialSeries a q (q * z) := by
            change
              (∑' n : ℕ,
                (z * qBinomialTerm a q z n -
                  (a * z) * qBinomialTerm a q (q * z) n)) =
                _
            rw [(hsz.mul_left z).tsum_sub (hsqz.mul_left (a * z))]
            rw [hsz.tsum_mul_left, hsqz.tsum_mul_left]
            rfl
  linear_combination hseries

/--
Along the geometric orbit `q^N*z`, the analytic q-binomial series tends to
its constant term `1`.
-/
theorem tendsto_qBinomialSeries_qpow (a q z : ℂ)
    (hq : ‖q‖ < 1) (hz : ‖z‖ < 1) :
    Tendsto (fun N : ℕ => qBinomialSeries a q (q ^ N * z))
      atTop (𝓝 1) := by
  obtain ⟨C, hC⟩ := exists_qBinomialCoefficient_norm_bound a q hq
  have hC_nonneg : 0 ≤ C :=
    (norm_nonneg (qBinomialCoefficient a q 0)).trans (hC 0)
  have hbound : Summable (fun n : ℕ => C * ‖z‖ ^ n) :=
    (summable_geometric_of_lt_one (norm_nonneg z) hz).mul_left C
  let limitTerm : ℕ → ℂ := fun n => if n = 0 then 1 else 0
  have hpointwise (n : ℕ) :
      Tendsto
        (fun N : ℕ => qBinomialTerm a q (q ^ N * z) n)
        atTop (𝓝 (limitTerm n)) := by
    cases n with
    | zero =>
        simp [qBinomialTerm, limitTerm]
    | succ n =>
        have hqpow : ‖q ^ (n + 1)‖ < 1 := by
          rw [norm_pow]
          exact pow_lt_one₀ (norm_nonneg q) hq (Nat.succ_ne_zero n)
        have ht :=
          (tendsto_pow_atTop_nhds_zero_of_norm_lt_one hqpow).mul_const
            (z ^ (n + 1))
        have hc :
            Tendsto
              (fun _ : ℕ => qBinomialCoefficient a q (n + 1))
              atTop
              (𝓝 (qBinomialCoefficient a q (n + 1))) :=
          tendsto_const_nhds
        have hscaled :
            Tendsto
              (fun N : ℕ =>
                qBinomialCoefficient a q (n + 1) *
                  ((q ^ (n + 1)) ^ N * z ^ (n + 1)))
              atTop (𝓝 0) :=
          by simpa using hc.mul ht
        have hpow (N : ℕ) :
            (q ^ N) ^ (n + 1) = (q ^ (n + 1)) ^ N := by
          rw [← pow_mul, ← pow_mul, Nat.mul_comm]
        simpa only [qBinomialTerm, limitTerm, Nat.succ_ne_zero, if_false,
          mul_pow, hpow] using hscaled
  have hdominated :
      ∀ᶠ N : ℕ in atTop, ∀ n : ℕ,
        ‖qBinomialTerm a q (q ^ N * z) n‖ ≤ C * ‖z‖ ^ n := by
    exact Eventually.of_forall fun N n => by
      have hqN : ‖q ^ N‖ ≤ 1 := by
        rw [norm_pow]
        exact pow_le_one₀ (norm_nonneg q) hq.le
      have harg : ‖q ^ N * z‖ ≤ ‖z‖ := by
        rw [norm_mul]
        nlinarith [norm_nonneg z]
      rw [qBinomialTerm, norm_mul, norm_pow]
      exact mul_le_mul (hC n)
        (pow_le_pow_left₀ (norm_nonneg _) harg n)
        (pow_nonneg (norm_nonneg _) n) hC_nonneg
  have ht :=
    tendsto_tsum_of_dominated_convergence hbound hpointwise hdominated
  simpa [qBinomialSeries, limitTerm] using ht

/--
Iterating the functional equation gives the finite-product identity used to
pass to the analytic q-binomial theorem.
-/
theorem qBinomialSeries_iterate (a q z : ℂ)
    (hq : ‖q‖ < 1) (hz : ‖z‖ < 1) (N : ℕ) :
    Upstream.finiteQPoch z q N * qBinomialSeries a q z =
      Upstream.finiteQPoch (a * z) q N *
        qBinomialSeries a q (q ^ N * z) := by
  induction N with
  | zero =>
      simp
  | succ N ih =>
      have hzN : ‖q ^ N * z‖ < 1 := by
        rw [norm_mul, norm_pow]
        have hqN := pow_le_one₀ (norm_nonneg q) hq.le (n := N)
        nlinarith [norm_nonneg z]
      rw [Upstream.finiteQPoch_succ, Upstream.finiteQPoch_succ]
      calc
        (Upstream.finiteQPoch z q N * (1 - z * q ^ N)) *
              qBinomialSeries a q z =
            (1 - z * q ^ N) *
              (Upstream.finiteQPoch z q N *
                qBinomialSeries a q z) := by ring
        _ = (1 - z * q ^ N) *
              (Upstream.finiteQPoch (a * z) q N *
                qBinomialSeries a q (q ^ N * z)) := by rw [ih]
        _ = Upstream.finiteQPoch (a * z) q N *
              ((1 - q ^ N * z) *
                qBinomialSeries a q (q ^ N * z)) := by ring
        _ = Upstream.finiteQPoch (a * z) q N *
              ((1 - a * (q ^ N * z)) *
                qBinomialSeries a q (q * (q ^ N * z))) := by
                  rw [qBinomialSeries_functional a q (q ^ N * z) hq hzN]
        _ = (Upstream.finiteQPoch (a * z) q N *
              (1 - a * z * q ^ N)) *
                qBinomialSeries a q (q ^ (N + 1) * z) := by
                  rw [pow_succ']
                  ring_nf

/-! ## Analytic q-binomial theorem -/

/--
Denominator-cleared analytic q-binomial theorem. This form does not hide the
product denominator behind totalized division.
-/
theorem qBinomialTheorem_crossMultiplied (a q z : ℂ)
    (hq : ‖q‖ < 1) (hz : ‖z‖ < 1) :
    qPochhammerInfinity z q * qBinomialSeries a q z =
      qPochhammerInfinity (a * z) q := by
  have hleft :
      Tendsto
        (fun N : ℕ =>
          Upstream.finiteQPoch z q N * qBinomialSeries a q z)
        atTop
        (𝓝 (qPochhammerInfinity z q * qBinomialSeries a q z)) :=
    (tendsto_finiteQPoch_atTop z q hq).mul_const
      (qBinomialSeries a q z)
  have hright :
      Tendsto
        (fun N : ℕ =>
          Upstream.finiteQPoch (a * z) q N *
            qBinomialSeries a q (q ^ N * z))
        atTop
        (𝓝 (qPochhammerInfinity (a * z) q)) := by
    simpa using
      (tendsto_finiteQPoch_atTop (a * z) q hq).mul
        (tendsto_qBinomialSeries_qpow a q z hq hz)
  have hleft' :
      Tendsto
        (fun N : ℕ =>
          Upstream.finiteQPoch (a * z) q N *
            qBinomialSeries a q (q ^ N * z))
        atTop
        (𝓝 (qPochhammerInfinity z q * qBinomialSeries a q z)) :=
    hleft.congr' <|
      Eventually.of_forall fun N =>
        qBinomialSeries_iterate a q z hq hz N
  exact tendsto_nhds_unique hleft' hright

/--
If both the product parameter and the base have norm less than one, the
analytic q-Pochhammer product is nonzero.
-/
theorem qPochhammerInfinity_ne_zero_of_norm_lt_one
    (a q : ℂ) (ha : ‖a‖ < 1) (hq : ‖q‖ < 1) :
    qPochhammerInfinity a q ≠ 0 := by
  apply qPochhammerInfinity_ne_zero a q hq
  intro n
  rw [qPochhammerFactor]
  apply sub_ne_zero.mpr
  intro hfactor
  have hnorm : ‖a‖ * ‖q‖ ^ n = 1 := by
    rw [← norm_pow, ← norm_mul, ← hfactor]
    simp
  have hqpow : ‖q‖ ^ n ≤ 1 :=
    pow_le_one₀ (norm_nonneg q) hq.le
  have hlt : ‖a‖ * ‖q‖ ^ n < 1 := by
    nlinarith [norm_nonneg a, norm_nonneg q,
      pow_nonneg (norm_nonneg q) n]
  exact (ne_of_lt hlt) hnorm

/-- The analytic q-binomial theorem in quotient form. -/
theorem qBinomialTheorem (a q z : ℂ)
    (hq : ‖q‖ < 1) (hz : ‖z‖ < 1) :
    qBinomialSeries a q z =
      qPochhammerInfinity (a * z) q /
        qPochhammerInfinity z q := by
  apply (eq_div_iff ?_).mpr
  · simpa [mul_comm] using
      qBinomialTheorem_crossMultiplied a q z hq hz
  · exact qPochhammerInfinity_ne_zero_of_norm_lt_one z q hz hq

end RNotes

end

section
set_option autoImplicit true
set_option relaxedAutoImplicit true

/-!
# The `h = 2` Heine transformation

Theorem 1.2.1 of Andrews--Berndt Part II is a generalized Heine
transformation.  The corollaries beginning with Entry 1.4.1 repeatedly use
its `h = 2` case.  This file proves that analytic transformation from the
q-binomial theorem.

The proof expands one quotient of shifted infinite products by the
q-binomial theorem, proves absolute summability of the resulting double
series, interchanges its two indices, and applies the q-binomial theorem a
second time.  Finite denominator admissibility is explicit throughout.
-/

namespace RNotes.PartII.Chapter01.Heine

open RNotes
open Filter
open scoped Topology























/-! ## First q-binomial expansion -/



/-! ## Second q-binomial expansion -/



/-! ## Fubini assembly -/







/-! ## The `h = 2` Heine transformation -/







/-! ## Denominator-free product-tail form

Keeping the infinite tails after the finite prefixes removes the temporary
`c` and `a*t` denominators from the `h=2` transformation. -/



















end RNotes.PartII.Chapter01.Heine

end

section
set_option autoImplicit true
set_option relaxedAutoImplicit true

/-!
# The parity-split Heine transformation

Theorem 1.2.2 of Andrews--Berndt Part II applies Heine's method and then
separates the second summation index into its even and odd parts.  Entries
1.4.6--1.4.8 use precisely this transformation.

This file proves the denominator-cleared analytic theorem.  As in
`Heine.lean`, the proof expands a quotient of shifted infinite products,
justifies the double-series interchange by absolute summability, and applies
the q-binomial theorem to the even and odd columns separately.
-/

namespace RNotes.PartII.Chapter01.ParityHeine

open RNotes
open Filter
open scoped Topology

























/-! ## First q-binomial expansion -/







/-! ## Even and odd column transformations -/























/-! ## Theorem 1.2.2 -/



end RNotes.PartII.Chapter01.ParityHeine

end

section
set_option autoImplicit true
set_option relaxedAutoImplicit true

/-!
# Part II, Entry 1.4.1

The source obtains this identity from Theorem 1.2.1 by setting `h = 2`,
`t = k*q²`, and replacing its parameters by

`A = c*q/k`, `B = a*q`, and `C = -b*q²`.

The printed formula contains finite and infinite q-Pochhammer denominators.
Their nonvanishing is not implied by the printed norm conditions, so the
formalization states finite denominator admissibility explicitly, proves a
denominator-cleared identity, and recovers the printed quotient only on the
regular locus.
-/

namespace RNotes.PartII.Chapter01.Entry_1_4_1

open RNotes
open Filter
open scoped Topology





















/-! ## Consequences of the printed norm conditions -/









/-! ## Exact termwise substitution -/























/-! ## Analytic convergence of the source series -/





/-! ## Source relation and capstone theorems -/









end RNotes.PartII.Chapter01.Entry_1_4_1

end

section
set_option autoImplicit true
set_option relaxedAutoImplicit true

/-!
# Part II, Entry 1.4.2

The source obtains this identity from Theorem 1.2.1 by setting `h = 2`,
`B = q`, `t = q²`, `A = a*q`, and `C = -b*q²`.

The printed hypothesis `‖b*q‖ < 1` is combined with the chapter convention
`‖q‖ < 1`.  It does not exclude zeros in the two finite q-Pochhammer
denominators, so their admissibility is stated separately.  The proof reduces
the source series termwise to the `h = 2` Heine transformation and treats the
boundary case `q = 0` directly.
-/

namespace RNotes.PartII.Chapter01.Entry_1_4_2

open RNotes
open scoped Topology

















/-! ## Finite product algebra -/









/-! ## Exact termwise specialization -/









/-! ## Boundary case and convergence -/













/-! ## Infinite product algebra and capstones -/











end RNotes.PartII.Chapter01.Entry_1_4_2

end

section
set_option autoImplicit true
set_option relaxedAutoImplicit true

/-!
# Ramanujan's direct two-parameter theta function

The direct exponent convention avoids square-root choices when translating
`f(a,b)` into a `q,z` theta parametrization.
-/

namespace RNotes

open Filter Topology











/-! ## Unilateral decomposition and convergence -/





















/-- One unilateral tail of a direct Ramanujan theta series. -/
def thetaNatTerm (c q : ℂ) (n : ℕ) : ℂ :=
  c ^ n * q ^ Nat.choose n 2

theorem choose_two_succ (n : ℕ) :
    Nat.choose (n + 1) 2 = Nat.choose n 2 + n := by
  rw [show 2 = Nat.succ 1 by rfl, Nat.choose_succ_succ]
  simp [Nat.choose_one_right, Nat.add_comm]

theorem forward_triangular_eq_choose_add (n : ℕ) :
    n * (n + 1) / 2 = Nat.choose n 2 + n := by
  calc
    n * (n + 1) / 2 = Nat.choose (n + 1) 2 := by
      rw [Nat.choose_two_right]
      simp [Nat.mul_comm]
    _ = Nat.choose n 2 + n := choose_two_succ n

theorem thetaNatTerm_succ (c q : ℂ) (n : ℕ) :
    thetaNatTerm c q (n + 1) = (c * q ^ n) * thetaNatTerm c q n := by
  rw [thetaNatTerm, thetaNatTerm, choose_two_succ, pow_succ, pow_add]
  ring

/--
The quadratic unilateral tail is summable for `‖q‖ < 1`.

This is the elementary ratio estimate used for both tails of `f(a,b)`.
-/
theorem summable_thetaNatTerm (c q : ℂ) (hq : ‖q‖ < 1) :
    Summable (thetaNatTerm c q) := by
  refine summable_of_ratio_norm_eventually_le (by norm_num : (1 / 2 : ℝ) < 1) ?_
  have hqpow : Tendsto (fun n : ℕ => ‖q‖ ^ n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg q) hq
  have hscale : Tendsto (fun n : ℕ => ‖c‖ * ‖q‖ ^ n) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds.mul hqpow :
      Tendsto (fun n : ℕ => ‖c‖ * ‖q‖ ^ n) atTop (𝓝 (‖c‖ * 0)))
  have hev : ∀ᶠ n : ℕ in atTop, ‖c‖ * ‖q‖ ^ n ≤ (1 / 2 : ℝ) :=
    hscale.eventually (eventually_le_nhds (by norm_num : (0 : ℝ) < 1 / 2))
  filter_upwards [hev] with n hn
  calc
    ‖thetaNatTerm c q (n + 1)‖ =
        (‖c‖ * ‖q‖ ^ n) * ‖thetaNatTerm c q n‖ := by
          simp [thetaNatTerm_succ, norm_pow]
    _ ≤ (1 / 2 : ℝ) * ‖thetaNatTerm c q n‖ :=
      mul_le_mul_of_nonneg_right hn (norm_nonneg _)







/-! ## Degenerate parameters -/





/-! ## The exceptional specialization `f(-1,b)` -/



























end RNotes

end

section
set_option autoImplicit true
set_option relaxedAutoImplicit true

/-!
# Part II, Entry 1.3.1: q-Gauss summation

The source quotient and the denominator-cleared analytic identity are kept
distinct. The proof derives a telescoping q-difference equation for the
series, iterates it, and passes to the analytic product limit by dominated
convergence.
-/

namespace RNotes.PartII.Chapter01.QGauss

open RNotes
open Filter
open scoped Topology

noncomputable def term (a b c q : ℂ) (n : ℕ) : ℂ :=
  RNotes.Upstream.finiteQPoch (1 / b) q n *
      RNotes.Upstream.finiteQPoch (1 / c) q n /
    (RNotes.Upstream.finiteQPoch a q n *
      RNotes.Upstream.finiteQPoch q q n) *
    (a * b * c) ^ n

noncomputable def series (a b c q : ℂ) : ℂ :=
  ∑' n : ℕ, term a b c q n

def SeriesSummable (a b c q : ℂ) : Prop :=
  Summable (term a b c q)

/-- The hypotheses printed locally with Entry 1.3.1. -/
def printedLocalDomain (a b c : ℂ) : Prop :=
  ‖a * b * c‖ < 1 ∧ b * c ≠ 0

/-- The chapter-wide convention, stated in Section 1.1 rather than at the entry. -/
def chapterDomain (q : ℂ) : Prop :=
  ‖q‖ < 1

/-- No finite denominator `(a;q)_n` in the summand vanishes. -/
def DenominatorAdmissible (a q : ℂ) : Prop :=
  ∀ n : ℕ, RNotes.Upstream.finiteQPoch a q n ≠ 0

def sourceDomain (a b c q : ℂ) : Prop :=
  chapterDomain q ∧ printedLocalDomain a b c

/-! ## Analytic admissibility and convergence -/

/--
The chapter-wide condition `‖q‖ < 1` makes every finite Euler denominator
`(q;q)_n` nonzero.
-/
theorem finiteEulerDenominator_ne_zero (q : ℂ)
    (hq : chapterDomain q) (n : ℕ) :
    RNotes.Upstream.finiteQPoch q q n ≠ 0 :=
  finiteEulerPochhammer_ne_zero q hq n

/--
Finite denominator admissibility for `(a;q)_n` implies nonvanishing of the
analytic denominator `(a;q)_∞`.
-/
theorem analyticDenominator_ne_zero (a q : ℂ)
    (hq : chapterDomain q) (ha : DenominatorAdmissible a q) :
    qPochhammerInfinity a q ≠ 0 :=
  qPochhammerInfinity_ne_zero_of_finiteQPoch a q hq ha

/--
On the source domain, with the finite `(a;q)_n` poles excluded, the q-Gauss
summand series is absolutely summable. The non-geometric coefficient converges
to a quotient of four analytic q-Pochhammer products and is therefore bounded;
comparison with `‖a*b*c‖^n` then proves summability.
-/
theorem seriesSummable (a b c q : ℂ)
    (hsource : sourceDomain a b c q)
    (ha : DenominatorAdmissible a q) :
    SeriesSummable a b c q := by
  rcases hsource with ⟨hq, hr, _hbc⟩
  let coefficient : ℕ → ℂ := fun n =>
    RNotes.Upstream.finiteQPoch (1 / b) q n *
        RNotes.Upstream.finiteQPoch (1 / c) q n /
      (RNotes.Upstream.finiteQPoch a q n *
        RNotes.Upstream.finiteQPoch q q n)
  have hcoefficient :
      Tendsto coefficient atTop
        (𝓝
          ((qPochhammerInfinity (1 / b) q *
              qPochhammerInfinity (1 / c) q) /
            (qPochhammerInfinity a q *
              qPochhammerInfinity q q))) := by
    apply
      ((tendsto_finiteQPoch_atTop (1 / b) q hq).mul
        (tendsto_finiteQPoch_atTop (1 / c) q hq)).div
        ((tendsto_finiteQPoch_atTop a q hq).mul
          (tendsto_finiteQPoch_atTop q q hq))
    exact mul_ne_zero
      (analyticDenominator_ne_zero a q hq ha)
      (eulerPochhammerInfinity_ne_zero q hq)
  obtain ⟨C, hC⟩ :=
    (Metric.isBounded_range_of_tendsto coefficient hcoefficient).exists_norm_le
  have hgeom : Summable (fun n : ℕ => C * ‖a * b * c‖ ^ n) :=
    (summable_geometric_of_lt_one (norm_nonneg (a * b * c)) hr).mul_left C
  refine hgeom.of_norm_bounded ?_
  intro n
  rw [term, norm_mul, norm_pow]
  exact mul_le_mul_of_nonneg_right
    (hC (coefficient n) ⟨n, rfl⟩)
    (pow_nonneg (norm_nonneg (a * b * c)) n)

/-! ## q-difference equation -/

/-- Finite denominator admissibility is preserved by `a ↦ a*q`. -/
theorem denominatorAdmissible_shift (a q : ℂ)
    (ha : DenominatorAdmissible a q) :
    DenominatorAdmissible (a * q) q :=
  finiteQPoch_shift_ne_zero a q ha

/--
Changing `a` to `a*q` shifts the finite `(a;q)_n` denominator and introduces
the expected factor `q^n`.
-/
theorem term_parameter_shift (a b c q : ℂ)
    (hq : chapterDomain q)
    (ha : DenominatorAdmissible a q)
    (n : ℕ) :
    (1 - a * q ^ n) * term (a * q) b c q n =
      q ^ n * (1 - a) * term a b c q n := by
  have han := ha n
  have hasn := denominatorAdmissible_shift a q ha n
  have hqn := finiteEulerDenominator_ne_zero q hq n
  have hshift := finiteQPoch_parameter_shift a q n
  have hpow :
      (a * q * b * c) ^ n = q ^ n * (a * b * c) ^ n := by
    rw [show a * q * b * c = q * (a * b * c) by ring, mul_pow]
  have hratio :
      (1 - a * q ^ n) / RNotes.Upstream.finiteQPoch (a * q) q n =
        (1 - a) / RNotes.Upstream.finiteQPoch a q n := by
    apply (div_eq_div_iff hasn han).mpr
    simpa [mul_comm] using hshift.symm
  unfold term
  rw [hpow]
  field_simp [han, hasn, hqn] at hratio ⊢
  linear_combination
    (RNotes.Upstream.finiteQPoch (1 / b) q n *
      RNotes.Upstream.finiteQPoch (1 / c) q n *
      q ^ n * (a * b * c) ^ n) * hratio

/-- The first-order recurrence for consecutive q-Gauss summands. -/
theorem term_recurrence (a b c q : ℂ)
    (hq : chapterDomain q)
    (ha : DenominatorAdmissible a q)
    (n : ℕ) :
    (1 - a * q ^ n) * (1 - q ^ (n + 1)) *
        term a b c q (n + 1) =
      (1 - (1 / b) * q ^ n) * (1 - (1 / c) * q ^ n) *
        (a * b * c) * term a b c q n := by
  have han := ha n
  have hasn := ha (n + 1)
  have hqn := finiteEulerDenominator_ne_zero q hq n
  have hqsn := finiteEulerDenominator_ne_zero q hq (n + 1)
  unfold term
  field_simp [han, hasn, hqn, hqsn]
  rw [RNotes.Upstream.finiteQPoch_succ,
    RNotes.Upstream.finiteQPoch_succ,
    RNotes.Upstream.finiteQPoch_succ,
    RNotes.Upstream.finiteQPoch_succ]
  rw [show q * q ^ n = q ^ (n + 1) by rw [pow_succ']]
  rw [pow_succ]
  ring

/--
The difference between the two sides of the q-Gauss functional equation is
the difference of consecutive telescoping terms.
-/
theorem term_functional_telescope (a b c q : ℂ)
    (hsource : sourceDomain a b c q)
    (ha : DenominatorAdmissible a q)
    (n : ℕ) :
    (1 - a) * (1 - a * b * c) * term a b c q n -
        (1 - a * c) * (1 - a * b) * term (a * q) b c q n =
      (1 - a) * (1 - q ^ n) * term a b c q n -
        (1 - a) * (1 - q ^ (n + 1)) * term a b c q (n + 1) := by
  rcases hsource with ⟨hq, _hz, hbc⟩
  have hb : b ≠ 0 := fun hb => hbc (by simp [hb])
  have hc : c ≠ 0 := fun hc => hbc (by simp [hc])
  have hfactorA : 1 - a * q ^ n ≠ 0 := by
    simpa [qPochhammerFactor] using
      qPochhammerFactor_ne_zero_of_finiteQPoch a q ha n
  have hfactorQ : 1 - q ^ (n + 1) ≠ 0 := by
    simpa [qPochhammerFactor, ← pow_succ'] using
      eulerPochhammerFactor_ne_zero q hq n
  have hshift := term_parameter_shift a b c q hq ha n
  have hrec := term_recurrence a b c q hq ha n
  have hshift' :
      term (a * q) b c q n =
        (q ^ n * (1 - a) * term a b c q n) /
          (1 - a * q ^ n) := by
    apply (eq_div_iff hfactorA).mpr
    simpa [mul_comm] using hshift
  have hrec' :
      term a b c q (n + 1) =
        ((1 - (1 / b) * q ^ n) * (1 - (1 / c) * q ^ n) *
          (a * b * c) * term a b c q n) /
          ((1 - a * q ^ n) * (1 - q ^ (n + 1))) := by
    apply (eq_div_iff (mul_ne_zero hfactorA hfactorQ)).mpr
    simpa [mul_comm, mul_left_comm, mul_assoc] using hrec
  rw [hshift', hrec']
  field_simp [hfactorA, hfactorQ, hb, hc]
  ring

/-- The source domain is preserved by `a ↦ a*q`. -/
theorem sourceDomain_shift (a b c q : ℂ)
    (hsource : sourceDomain a b c q) :
    sourceDomain (a * q) b c q := by
  rcases hsource with ⟨hq, hz, hbc⟩
  refine ⟨hq, ?_, hbc⟩
  rw [show a * q * b * c = q * (a * b * c) by ring, norm_mul]
  exact mul_lt_one_of_nonneg_of_lt_one_left
    (norm_nonneg q) hq hz.le

/--
The q-Gauss series satisfies the first-order functional equation obtained by
summing the telescoping term identity.
-/
theorem series_functional (a b c q : ℂ)
    (hsource : sourceDomain a b c q)
    (ha : DenominatorAdmissible a q) :
    (1 - a) * (1 - a * b * c) * series a b c q =
      (1 - a * c) * (1 - a * b) * series (a * q) b c q := by
  have hq := hsource.1
  have hsourceShift := sourceDomain_shift a b c q hsource
  have haShift := denominatorAdmissible_shift a q ha
  have hsum := seriesSummable a b c q hsource ha
  have hsumShift :=
    seriesSummable (a * q) b c q hsourceShift haShift
  let difference : ℕ → ℂ := fun n =>
    (1 - a) * (1 - a * b * c) * term a b c q n -
      (1 - a * c) * (1 - a * b) * term (a * q) b c q n
  let telescoper : ℕ → ℂ := fun n =>
    (1 - a) * (1 - q ^ n) * term a b c q n
  have hdifference : Summable difference :=
    (hsum.mul_left ((1 - a) * (1 - a * b * c))).sub
      (hsumShift.mul_left ((1 - a * c) * (1 - a * b)))
  have hqterm : Summable (fun n : ℕ => q ^ n * term a b c q n) := by
    refine hsum.norm.of_norm_bounded ?_
    intro n
    rw [norm_mul, norm_pow]
    exact mul_le_of_le_one_left (norm_nonneg _)
      (pow_le_one₀ (norm_nonneg q) hq.le)
  have htelescoper : Summable telescoper := by
    have hfirst := hsum.mul_left (1 - a)
    have hsecond := hqterm.mul_left (1 - a)
    apply (hfirst.sub hsecond).congr
    intro n
    simp only [telescoper]
    ring
  have htelescoperShift : Summable (fun n : ℕ => telescoper (n + 1)) := by
    simpa [Function.comp_def] using
      htelescoper.comp_injective Nat.succ_injective
  have hsumDifference : (∑' n : ℕ, difference n) = 0 := by
    calc
      (∑' n : ℕ, difference n) =
          ∑' n : ℕ, (telescoper n - telescoper (n + 1)) :=
        tsum_congr fun n =>
          term_functional_telescope a b c q hsource ha n
      _ = (∑' n : ℕ, telescoper n) -
          ∑' n : ℕ, telescoper (n + 1) :=
        htelescoper.tsum_sub htelescoperShift
      _ = 0 := by
        rw [htelescoper.tsum_eq_zero_add]
        simp [telescoper]
  have hsumDifference' :
      (∑' n : ℕ, difference n) =
        (1 - a) * (1 - a * b * c) * series a b c q -
          (1 - a * c) * (1 - a * b) * series (a * q) b c q := by
    change
      (∑' n : ℕ,
        ((1 - a) * (1 - a * b * c) * term a b c q n -
          (1 - a * c) * (1 - a * b) * term (a * q) b c q n)) =
        _
    rw [(hsum.mul_left ((1 - a) * (1 - a * b * c))).tsum_sub
      (hsumShift.mul_left ((1 - a * c) * (1 - a * b)))]
    rw [hsum.tsum_mul_left, hsumShift.tsum_mul_left]
    rfl
  apply sub_eq_zero.mp
  rw [← hsumDifference']
  exact hsumDifference

/-- Denominator admissibility is preserved by `a ↦ a*q^N`. -/
theorem denominatorAdmissible_shift_pow (a q : ℂ)
    (ha : DenominatorAdmissible a q) (N : ℕ) :
    DenominatorAdmissible (a * q ^ N) q := by
  induction N with
  | zero =>
      simpa using ha
  | succ N ih =>
      have hshift := denominatorAdmissible_shift (a * q ^ N) q ih
      simpa [pow_succ, mul_assoc] using hshift

/-- The source domain is preserved by `a ↦ a*q^N`. -/
theorem sourceDomain_shift_pow (a b c q : ℂ)
    (hsource : sourceDomain a b c q) (N : ℕ) :
    sourceDomain (a * q ^ N) b c q := by
  induction N with
  | zero =>
      simpa using hsource
  | succ N ih =>
      have hshift := sourceDomain_shift (a * q ^ N) b c q ih
      simpa [pow_succ, mul_assoc] using hshift

/--
Finite iteration of the q-Gauss functional equation, with all four finite
q-Pochhammer factors kept explicit.
-/
theorem series_functional_iterate (a b c q : ℂ)
    (hsource : sourceDomain a b c q)
    (ha : DenominatorAdmissible a q)
    (N : ℕ) :
    RNotes.Upstream.finiteQPoch a q N *
        RNotes.Upstream.finiteQPoch (a * b * c) q N *
        series a b c q =
      RNotes.Upstream.finiteQPoch (a * c) q N *
        RNotes.Upstream.finiteQPoch (a * b) q N *
        series (a * q ^ N) b c q := by
  induction N with
  | zero =>
      simp
  | succ N ih =>
      have hsourceN := sourceDomain_shift_pow a b c q hsource N
      have haN := denominatorAdmissible_shift_pow a q ha N
      have hfunctional :=
        series_functional (a * q ^ N) b c q hsourceN haN
      rw [RNotes.Upstream.finiteQPoch_succ,
        RNotes.Upstream.finiteQPoch_succ,
        RNotes.Upstream.finiteQPoch_succ,
        RNotes.Upstream.finiteQPoch_succ]
      calc
        (RNotes.Upstream.finiteQPoch a q N * (1 - a * q ^ N)) *
              (RNotes.Upstream.finiteQPoch (a * b * c) q N *
                (1 - a * b * c * q ^ N)) *
              series a b c q =
            (1 - a * q ^ N) * (1 - a * b * c * q ^ N) *
              (RNotes.Upstream.finiteQPoch a q N *
                RNotes.Upstream.finiteQPoch (a * b * c) q N *
                series a b c q) := by ring
        _ = (1 - a * q ^ N) * (1 - a * b * c * q ^ N) *
              (RNotes.Upstream.finiteQPoch (a * c) q N *
                RNotes.Upstream.finiteQPoch (a * b) q N *
                series (a * q ^ N) b c q) := by rw [ih]
        _ = RNotes.Upstream.finiteQPoch (a * c) q N *
              RNotes.Upstream.finiteQPoch (a * b) q N *
              ((1 - a * q ^ N) * (1 - (a * q ^ N) * b * c) *
                series (a * q ^ N) b c q) := by ring
        _ = RNotes.Upstream.finiteQPoch (a * c) q N *
              RNotes.Upstream.finiteQPoch (a * b) q N *
              ((1 - (a * q ^ N) * c) * (1 - (a * q ^ N) * b) *
                series ((a * q ^ N) * q) b c q) := by rw [hfunctional]
        _ = (RNotes.Upstream.finiteQPoch (a * c) q N *
              (1 - a * c * q ^ N)) *
              (RNotes.Upstream.finiteQPoch (a * b) q N *
                (1 - a * b * q ^ N)) *
              series (a * q ^ (N + 1)) b c q := by
                rw [pow_succ']
                ring_nf

/-! ## Limit of the shifted series -/

/--
The inverses of all shifted finite denominators `(a*q^N;q)_n` have a single
uniform norm bound. The finite splitting identity reduces this two-index
family to a convergent prefix sequence and its inverses.
-/
theorem exists_shiftedDenominator_inv_norm_bound (a q : ℂ)
    (hq : chapterDomain q)
    (ha : DenominatorAdmissible a q) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ N n : ℕ,
      ‖(RNotes.Upstream.finiteQPoch (a * q ^ N) q n)⁻¹‖ ≤ D := by
  have hlimit := tendsto_finiteQPoch_atTop a q hq
  have hlimit_ne := analyticDenominator_ne_zero a q hq ha
  obtain ⟨B, hB_pos, hB⟩ :=
    (Metric.isBounded_range_of_tendsto
      (fun n : ℕ => RNotes.Upstream.finiteQPoch a q n)
      hlimit).exists_pos_norm_le
  obtain ⟨E, hE_pos, hE⟩ :=
    (Metric.isBounded_range_of_tendsto
      (fun n : ℕ => (RNotes.Upstream.finiteQPoch a q n)⁻¹)
      (hlimit.inv₀ hlimit_ne)).exists_pos_norm_le
  refine ⟨B * E, mul_nonneg hB_pos.le hE_pos.le, fun N n => ?_⟩
  have hshift := denominatorAdmissible_shift_pow a q ha N n
  have htotal := ha (N + n)
  have hprefix := ha N
  have hsplit := finiteQPoch_add a q N n
  have hinverse :
      (RNotes.Upstream.finiteQPoch (a * q ^ N) q n)⁻¹ =
        RNotes.Upstream.finiteQPoch a q N *
          (RNotes.Upstream.finiteQPoch a q (N + n))⁻¹ := by
    field_simp [hshift, htotal, hprefix]
    rw [hsplit]
    ring
  rw [hinverse, norm_mul]
  exact mul_le_mul (hB _ ⟨N, rfl⟩) (hE _ ⟨N + n, rfl⟩)
    (norm_nonneg _) hB_pos.le

/--
As `N → ∞`, the q-Gauss series with parameter `a*q^N` tends to its constant
term. Uniform control of shifted denominators supplies the dominating
geometric series.
-/
theorem tendsto_series_parameter_qpow (a b c q : ℂ)
    (hsource : sourceDomain a b c q)
    (ha : DenominatorAdmissible a q) :
    Tendsto (fun N : ℕ => series (a * q ^ N) b c q)
      atTop (𝓝 1) := by
  let coefficient : ℕ → ℂ := fun n =>
    RNotes.Upstream.finiteQPoch (1 / b) q n *
      RNotes.Upstream.finiteQPoch (1 / c) q n /
        RNotes.Upstream.finiteQPoch q q n
  have hq := hsource.1
  have hz := hsource.2.1
  have hcoefficient :
      Tendsto coefficient atTop
        (𝓝
          ((qPochhammerInfinity (1 / b) q *
              qPochhammerInfinity (1 / c) q) /
            qPochhammerInfinity q q)) := by
    exact
      ((tendsto_finiteQPoch_atTop (1 / b) q hq).mul
        (tendsto_finiteQPoch_atTop (1 / c) q hq)).div
        (tendsto_finiteQPoch_atTop q q hq)
        (eulerPochhammerInfinity_ne_zero q hq)
  obtain ⟨C, hC_pos, hC⟩ :=
    (Metric.isBounded_range_of_tendsto coefficient hcoefficient).exists_pos_norm_le
  obtain ⟨D, hD_nonneg, hD⟩ :=
    exists_shiftedDenominator_inv_norm_bound a q hq ha
  have hbound :
      Summable (fun n : ℕ => (C * D) * ‖a * b * c‖ ^ n) :=
    (summable_geometric_of_lt_one (norm_nonneg (a * b * c)) hz).mul_left
      (C * D)
  let limitTerm : ℕ → ℂ := fun n => if n = 0 then 1 else 0
  have htermEq (N n : ℕ) :
      term (a * q ^ N) b c q n =
        coefficient n *
          (RNotes.Upstream.finiteQPoch (a * q ^ N) q n)⁻¹ *
          (q ^ N * (a * b * c)) ^ n := by
    simp only [term, coefficient, div_eq_mul_inv, mul_inv_rev]
    rw [show a * q ^ N * b * c = q ^ N * (a * b * c) by ring]
    ring
  have hpointwise (n : ℕ) :
      Tendsto
        (fun N : ℕ => term (a * q ^ N) b c q n)
        atTop (𝓝 (limitTerm n)) := by
    cases n with
    | zero =>
        simp [term, limitTerm]
    | succ n =>
        have hden :=
          tendsto_finiteQPoch_parameter_qpow a q hq (n + 1)
        have hinv := hden.inv₀ one_ne_zero
        have hqpow : ‖q ^ (n + 1)‖ < 1 := by
          rw [norm_pow]
          exact pow_lt_one₀ (norm_nonneg q) hq (Nat.succ_ne_zero n)
        have hpow :
            Tendsto
              (fun N : ℕ => (q ^ N * (a * b * c)) ^ (n + 1))
              atTop (𝓝 0) := by
          have ht :=
            (tendsto_pow_atTop_nhds_zero_of_norm_lt_one hqpow).mul_const
              ((a * b * c) ^ (n + 1))
          have hpowEq (N : ℕ) :
              (q ^ N * (a * b * c)) ^ (n + 1) =
                (q ^ (n + 1)) ^ N * (a * b * c) ^ (n + 1) := by
            rw [mul_pow, ← pow_mul, ← pow_mul, Nat.mul_comm]
          simpa [hpowEq] using ht
        have hconstant :
            Tendsto
              (fun _ : ℕ => coefficient (n + 1))
              atTop (𝓝 (coefficient (n + 1))) :=
          tendsto_const_nhds
        have ht :
            Tendsto
              (fun N : ℕ =>
                coefficient (n + 1) *
                  (RNotes.Upstream.finiteQPoch
                    (a * q ^ N) q (n + 1))⁻¹ *
                  (q ^ N * (a * b * c)) ^ (n + 1))
              atTop (𝓝 0) := by
          simpa using (hconstant.mul hinv).mul hpow
        exact ht.congr' <|
          Eventually.of_forall fun N => (htermEq N (n + 1)).symm
  have hdominated :
      ∀ᶠ N : ℕ in atTop, ∀ n : ℕ,
        ‖term (a * q ^ N) b c q n‖ ≤
          (C * D) * ‖a * b * c‖ ^ n := by
    exact Eventually.of_forall fun N n => by
      rw [htermEq, norm_mul, norm_mul, norm_pow]
      have hqN : ‖q ^ N‖ ≤ 1 := by
        rw [norm_pow]
        exact pow_le_one₀ (norm_nonneg q) hq.le
      have harg :
          ‖q ^ N * (a * b * c)‖ ≤ ‖a * b * c‖ := by
        rw [norm_mul]
        exact mul_le_of_le_one_left (norm_nonneg _) hqN
      have hcoeffInv :
          ‖coefficient n‖ *
              ‖(RNotes.Upstream.finiteQPoch (a * q ^ N) q n)⁻¹‖ ≤
            C * D :=
        mul_le_mul (hC _ ⟨n, rfl⟩) (hD N n)
          (norm_nonneg _) hC_pos.le
      exact mul_le_mul hcoeffInv
        (pow_le_pow_left₀ (norm_nonneg _) harg n)
        (pow_nonneg (norm_nonneg _) n)
        (mul_nonneg hC_pos.le hD_nonneg)
  have ht :=
    tendsto_tsum_of_dominated_convergence hbound hpointwise hdominated
  simpa [series, limitTerm] using ht

noncomputable def crossMultipliedStatement (a b c q : ℂ) : Prop :=
  qPochhammerInfinity (a * c) q * qPochhammerInfinity (a * b) q =
    qPochhammerInfinity a q * qPochhammerInfinity (a * b * c) q *
      series a b c q



/-! ## Source relation and capstone theorems -/



/--
The denominator-cleared q-Gauss identity holds on the printed source domain
once the summand's finite `(a;q)_n` poles are excluded.
-/
theorem crossMultiplied (a b c q : ℂ)
    (hsource : sourceDomain a b c q)
    (ha : DenominatorAdmissible a q) :
    crossMultipliedStatement a b c q := by
  have hq := hsource.1
  have hleft :
      Tendsto
        (fun N : ℕ =>
          RNotes.Upstream.finiteQPoch a q N *
            RNotes.Upstream.finiteQPoch (a * b * c) q N *
            series a b c q)
        atTop
        (𝓝
          (qPochhammerInfinity a q *
            qPochhammerInfinity (a * b * c) q *
            series a b c q)) := by
    simpa using
      ((tendsto_finiteQPoch_atTop a q hq).mul
        (tendsto_finiteQPoch_atTop (a * b * c) q hq)).mul_const
        (series a b c q)
  have hright :
      Tendsto
        (fun N : ℕ =>
          RNotes.Upstream.finiteQPoch (a * c) q N *
            RNotes.Upstream.finiteQPoch (a * b) q N *
            series (a * q ^ N) b c q)
        atTop
        (𝓝
          (qPochhammerInfinity (a * c) q *
            qPochhammerInfinity (a * b) q)) := by
    simpa using
      ((tendsto_finiteQPoch_atTop (a * c) q hq).mul
        (tendsto_finiteQPoch_atTop (a * b) q hq)).mul
        (tendsto_series_parameter_qpow a b c q hsource ha)
  have hleft' :
      Tendsto
        (fun N : ℕ =>
          RNotes.Upstream.finiteQPoch (a * c) q N *
            RNotes.Upstream.finiteQPoch (a * b) q N *
            series (a * q ^ N) b c q)
        atTop
        (𝓝
          (qPochhammerInfinity a q *
            qPochhammerInfinity (a * b * c) q *
            series a b c q)) :=
    hleft.congr' <|
      Eventually.of_forall fun N =>
        series_functional_iterate a b c q hsource ha N
  have hidentity := tendsto_nhds_unique hleft' hright
  simpa [crossMultipliedStatement] using hidentity.symm



end RNotes.PartII.Chapter01.QGauss

end

section
set_option autoImplicit true
set_option relaxedAutoImplicit true

/-!
# Part II, Entry 1.3.2: a limiting case of q-Gauss

The source prints

`(-a*q;q)_∞ / (b*q;q)_∞ =
  ∑ n, (-b/a;q)_n * a^n * q^(n*(n+1)/2) /
    ((q;q)_n * (b*q;q)_n)`.

Its phrase “for any complex numbers `a` and `b`” needs two qualifications:
the displayed summand contains `b / a`, and its finite `(b*q;q)_n`
denominators may vanish.  We therefore distinguish the literal summand from
its polynomial continuation in `a`, and state denominator assumptions
explicitly.
-/

namespace RNotes.PartII.Chapter01.Entry_1_3_2

open RNotes
open Filter
open scoped Topology

/-- The chapter-wide convention `‖q‖ < 1`. -/
def chapterDomain (q : ℂ) : Prop :=
  ‖q‖ < 1

/-- No finite denominator `(b*q;q)_n` in the summand vanishes. -/
def DenominatorAdmissible (b q : ℂ) : Prop :=
  ∀ n : ℕ, RNotes.Upstream.finiteQPoch (b * q) q n ≠ 0





/-- The summand exactly as printed in Entry 1.3.2. -/
noncomputable def literalTerm (a b q : ℂ) (n : ℕ) : ℂ :=
  RNotes.Upstream.finiteQPoch (-b / a) q n *
      a ^ n * q ^ RNotesQseries.triangular n /
    (RNotes.Upstream.finiteQPoch q q n *
      RNotes.Upstream.finiteQPoch (b * q) q n)

/--
The polynomial numerator
`∏_{k<n} (a + b*q^k)` removes the apparent singularity at `a = 0`.
-/
noncomputable def scaledFinitePoch (a b q : ℂ) (n : ℕ) : ℂ :=
  ∏ k ∈ Finset.range n, (a + b * q ^ k)

/-- The termwise polynomial continuation of the printed summand at `a = 0`. -/
noncomputable def extendedTerm (a b q : ℂ) (n : ℕ) : ℂ :=
  scaledFinitePoch a b q n * q ^ RNotesQseries.triangular n /
    (RNotes.Upstream.finiteQPoch q q n *
      RNotes.Upstream.finiteQPoch (b * q) q n)

/-- The source series, represented through its polynomial continuation. -/
noncomputable def series (a b q : ℂ) : ℂ :=
  ∑' n : ℕ, extendedTerm a b q n

/-- The non-quadratic coefficient in the literal summand. -/
noncomputable def coefficient (a b q : ℂ) (n : ℕ) : ℂ :=
  RNotes.Upstream.finiteQPoch (-b / a) q n /
    (RNotes.Upstream.finiteQPoch q q n *
      RNotes.Upstream.finiteQPoch (b * q) q n)

/-- The inverse of the two finite denominators in the extended summand. -/
noncomputable def denominatorCoefficient (b q : ℂ) (n : ℕ) : ℂ :=
  (RNotes.Upstream.finiteQPoch q q n *
    RNotes.Upstream.finiteQPoch (b * q) q n)⁻¹

/-- A polynomial form of the factor left after the q-Gauss parameter tends to zero. -/
noncomputable def deformation (q t : ℂ) (n : ℕ) : ℂ :=
  ∏ k ∈ Finset.range n, q * (q ^ k - t)

/-- The summand obtained before taking the auxiliary q-Gauss parameter to zero. -/
noncomputable def deformedTerm (a b q : ℂ) (N n : ℕ) : ℂ :=
  coefficient a b q n * a ^ n * deformation q (q ^ N) n

/-- The q-Gauss series before its auxiliary parameter tends to zero. -/
noncomputable def deformedSeries (a b q : ℂ) (N : ℕ) : ℂ :=
  ∑' n : ℕ, deformedTerm a b q N n

@[simp] theorem scaledFinitePoch_zero (a b q : ℂ) :
    scaledFinitePoch a b q 0 = 1 := by
  simp [scaledFinitePoch]

theorem scaledFinitePoch_succ (a b q : ℂ) (n : ℕ) :
    scaledFinitePoch a b q (n + 1) =
      scaledFinitePoch a b q n * (a + b * q ^ n) := by
  simp [scaledFinitePoch, Finset.prod_range_succ]

@[simp] theorem finiteQPoch_zero_parameter (q : ℂ) (n : ℕ) :
    RNotes.Upstream.finiteQPoch 0 q n = 1 := by
  induction n with
  | zero =>
      simp
  | succ n ih =>
      rw [RNotes.Upstream.finiteQPoch_succ, ih]
      simp

/--
Away from `a = 0`, the polynomial numerator is exactly
`(-b/a;q)_n * a^n`.
-/
theorem finitePoch_mul_pow_eq_scaledFinitePoch (a b q : ℂ)
    (ha : a ≠ 0) (n : ℕ) :
    RNotes.Upstream.finiteQPoch (-b / a) q n * a ^ n =
      scaledFinitePoch a b q n := by
  induction n with
  | zero =>
      simp [scaledFinitePoch]
  | succ n ih =>
      rw [RNotes.Upstream.finiteQPoch_succ, pow_succ,
        scaledFinitePoch_succ, ← ih]
      field_simp [ha]
      ring

/-- On the literal domain, the printed term equals its polynomial continuation. -/
theorem literalTerm_eq_extendedTerm (a b q : ℂ)
    (ha : a ≠ 0) (n : ℕ) :
    literalTerm a b q n = extendedTerm a b q n := by
  rw [literalTerm, extendedTerm,
    finitePoch_mul_pow_eq_scaledFinitePoch a b q ha n]

@[simp] theorem deformation_zero (q t : ℂ) :
    deformation q t 0 = 1 := by
  simp [deformation]

theorem deformation_succ (q t : ℂ) (n : ℕ) :
    deformation q t (n + 1) =
      deformation q t n * (q * (q ^ n - t)) := by
  simp [deformation, Finset.prod_range_succ]

/-- The deformation specializes to the triangular power at `t = 0`. -/
theorem deformation_at_zero (q : ℂ) (n : ℕ) :
    deformation q 0 n = q ^ RNotesQseries.triangular n := by
  induction n with
  | zero =>
      simp [deformation]
  | succ n ih =>
      rw [deformation_succ, ih, RNotesQseries.triangular_succ,
        pow_add, pow_succ]
      ring

/--
For nonzero `t`, the polynomial deformation is the finite factor appearing
after the q-Gauss substitution
`A=b*q`, `B=t`, `C=-a/b`.
-/
theorem finitePoch_inv_mul_pow_eq_deformation (q t : ℂ)
    (ht : t ≠ 0) (n : ℕ) :
    RNotes.Upstream.finiteQPoch (1 / t) q n * (-q * t) ^ n =
      deformation q t n := by
  induction n with
  | zero =>
      simp [deformation]
  | succ n ih =>
      rw [RNotes.Upstream.finiteQPoch_succ, pow_succ,
        deformation_succ, ← ih]
      field_simp [ht]
      ring

/-- For each fixed index, the deformation tends to the triangular power. -/
theorem tendsto_deformation_qpow (q : ℂ) (hq : chapterDomain q)
    (n : ℕ) :
    Tendsto (fun N : ℕ => deformation q (q ^ N) n)
      atTop (𝓝 (q ^ RNotesQseries.triangular n)) := by
  have hqpow : Tendsto (fun N : ℕ => q ^ N) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_norm_lt_one hq
  have ht :
      Tendsto (fun t : ℂ => deformation q t n)
        (𝓝 0) (𝓝 (deformation q 0 n)) := by
    unfold deformation
    apply tendsto_finset_prod (Finset.range n)
    intro k _hk
    exact tendsto_const_nhds.mul (tendsto_const_nhds.sub tendsto_id)
  first | exact ht.comp hqpow | (have hsimpa_aux := ht.comp hqpow; simp [deformation_at_zero] at hsimpa_aux; exact hsimpa_aux) | (have hsimpa_aux := ht.comp hqpow; simp [deformation_at_zero] at hsimpa_aux ⊢; exact hsimpa_aux) | simpa [deformation_at_zero] using ht.comp hqpow

/--
The finite-product coefficient in the literal summand is bounded on the
admissible domain.
-/
theorem exists_coefficient_norm_bound (a b q : ℂ)
    (hq : chapterDomain q) (hb : DenominatorAdmissible b q) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, ‖coefficient a b q n‖ ≤ C := by
  have hbInfinity :
      qPochhammerInfinity (b * q) q ≠ 0 :=
    qPochhammerInfinity_ne_zero_of_finiteQPoch (b * q) q hq hb
  have hcoefficient :
      Tendsto (coefficient a b q) atTop
        (𝓝
          (qPochhammerInfinity (-b / a) q /
            (qPochhammerInfinity q q *
              qPochhammerInfinity (b * q) q))) := by
    exact
      (tendsto_finiteQPoch_atTop (-b / a) q hq).div
        ((tendsto_finiteQPoch_atTop q q hq).mul
          (tendsto_finiteQPoch_atTop (b * q) q hq))
        (mul_ne_zero (eulerPochhammerInfinity_ne_zero q hq) hbInfinity)
  obtain ⟨C, hC_pos, hC⟩ :=
    (Metric.isBounded_range_of_tendsto
      (coefficient a b q) hcoefficient).exists_pos_norm_le
  exact ⟨C, hC_pos, fun n => hC _ ⟨n, rfl⟩⟩

/--
Before its truncation index, the polynomial deformation is bounded by the
quadratic theta term with linear coefficient `2*q`.
-/
theorem norm_deformation_qpow_le (q : ℂ) (hq : chapterDomain q)
    (N n : ℕ) (hn : n ≤ N) :
    ‖deformation q (q ^ N) n‖ ≤ ‖thetaNatTerm (2 * q) q n‖ := by
  induction n with
  | zero =>
      simp [deformation, thetaNatTerm]
  | succ n ih =>
      have hnN : n ≤ N := le_trans (Nat.le_succ n) hn
      have hpow : ‖q‖ ^ N ≤ ‖q‖ ^ n :=
        pow_le_pow_of_le_one (norm_nonneg q) hq.le hnN
      have hsub :
          ‖q ^ n - q ^ N‖ ≤ ‖q‖ ^ n + ‖q‖ ^ N := by
        simpa only [norm_pow] using norm_sub_le (q ^ n) (q ^ N)
      have hfactor :
          ‖q * (q ^ n - q ^ N)‖ ≤
            ‖(2 * q) * q ^ n‖ := by
        calc
          ‖q * (q ^ n - q ^ N)‖ =
              ‖q‖ * ‖q ^ n - q ^ N‖ := norm_mul _ _
          _ ≤
              ‖q‖ * (‖q‖ ^ n + ‖q‖ ^ N) :=
            mul_le_mul_of_nonneg_left hsub (norm_nonneg q)
          _ ≤ ‖q‖ * (‖q‖ ^ n + ‖q‖ ^ n) :=
            mul_le_mul_of_nonneg_left
              (add_le_add_right hpow _) (norm_nonneg q)
          _ = ‖(2 * q) * q ^ n‖ := by
            simp
            ring
      rw [deformation_succ, thetaNatTerm_succ, norm_mul, norm_mul]
      simpa [mul_comm] using
        mul_le_mul (ih hnN) hfactor (norm_nonneg _)
          (norm_nonneg _)

/-- Past the truncation index, the q-Gauss deformation vanishes. -/
theorem deformation_qpow_eq_zero (q : ℂ) (N n : ℕ) (hN : N < n) :
    deformation q (q ^ N) n = 0 := by
  rw [deformation]
  apply Finset.prod_eq_zero (Finset.mem_range.mpr hN)
  simp

/--
All deformed summands have one summable majorant, independently of the
q-Gauss truncation index.
-/
theorem norm_deformedTerm_le (a b q : ℂ)
    (hq : chapterDomain q) (C : ℝ)
    (hC : ∀ n : ℕ, ‖coefficient a b q n‖ ≤ C)
    (N n : ℕ) :
    ‖deformedTerm a b q N n‖ ≤
      C * ‖thetaNatTerm (2 * a * q) q n‖ := by
  have hC_nonneg : 0 ≤ C :=
    (norm_nonneg (coefficient a b q 0)).trans (hC 0)
  by_cases hn : n ≤ N
  · rw [deformedTerm, norm_mul, norm_mul]
    have hdeform := norm_deformation_qpow_le q hq N n hn
    have htheta :
        ‖a ^ n‖ * ‖thetaNatTerm (2 * q) q n‖ =
          ‖thetaNatTerm (2 * a * q) q n‖ := by
      simp only [thetaNatTerm, norm_mul, norm_pow]
      ring
    calc
      ‖coefficient a b q n‖ * ‖a ^ n‖ *
            ‖deformation q (q ^ N) n‖ ≤
          (C * ‖a ^ n‖) * ‖deformation q (q ^ N) n‖ :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (hC n) (norm_nonneg _))
          (norm_nonneg _)
      _ ≤ (C * ‖a ^ n‖) * ‖thetaNatTerm (2 * q) q n‖ :=
        mul_le_mul_of_nonneg_left hdeform
          (mul_nonneg hC_nonneg (norm_nonneg _))
      _ = C * ‖thetaNatTerm (2 * a * q) q n‖ := by
        calc
          C * ‖a ^ n‖ * ‖thetaNatTerm (2 * q) q n‖ =
              C * (‖a ^ n‖ * ‖thetaNatTerm (2 * q) q n‖) := by ring
          _ = C * ‖thetaNatTerm (2 * a * q) q n‖ := by rw [htheta]
  · have hzero := deformation_qpow_eq_zero q N n (Nat.lt_of_not_ge hn)
    simp [deformedTerm, hzero,
      mul_nonneg hC_nonneg (norm_nonneg (thetaNatTerm (2 * a * q) q n))]

/-- Each fixed deformed summand tends to the printed summand. -/
theorem tendsto_deformedTerm (a b q : ℂ)
    (hq : chapterDomain q) (n : ℕ) :
    Tendsto (fun N : ℕ => deformedTerm a b q N n)
      atTop (𝓝 (literalTerm a b q n)) := by
  have ht := tendsto_deformation_qpow q hq n
  have hc :
      Tendsto
        (fun _ : ℕ => coefficient a b q n * a ^ n)
        atTop (𝓝 (coefficient a b q n * a ^ n)) :=
    tendsto_const_nhds
  have hscaled := hc.mul ht
  have hliteral :
      literalTerm a b q n =
        (coefficient a b q n * a ^ n) *
          q ^ RNotesQseries.triangular n := by
    simp [coefficient, literalTerm, div_eq_mul_inv]
    ring
  rw [hliteral]
  simpa [deformedTerm] using hscaled

/--
Tannery's theorem passes the q-Gauss degeneration through the infinite sum.
The majorant is a quadratic theta tail, so no geometric restriction on `a`
is needed.
-/
theorem tendsto_deformedSeries (a b q : ℂ)
    (hq : chapterDomain q) (hb : DenominatorAdmissible b q) :
    Tendsto (deformedSeries a b q) atTop
      (𝓝 (∑' n : ℕ, literalTerm a b q n)) := by
  obtain ⟨C, hC_pos, hC⟩ :=
    exists_coefficient_norm_bound a b q hq hb
  have hbound :
      Summable (fun n : ℕ => C * ‖thetaNatTerm (2 * a * q) q n‖) :=
    (summable_thetaNatTerm (2 * a * q) q hq).norm.mul_left C
  have hdominated :
      ∀ᶠ N : ℕ in atTop, ∀ n : ℕ,
        ‖deformedTerm a b q N n‖ ≤
          C * ‖thetaNatTerm (2 * a * q) q n‖ :=
    Eventually.of_forall (norm_deformedTerm_le a b q hq C hC)
  have ht :=
    tendsto_tsum_of_dominated_convergence hbound
      (tendsto_deformedTerm a b q hq) hdominated
  first | exact ht | (have hsimpa_aux := ht; simp [deformedSeries] at hsimpa_aux; exact hsimpa_aux) | (have hsimpa_aux := ht; simp [deformedSeries] at hsimpa_aux ⊢; exact hsimpa_aux) | simpa [deformedSeries] using ht

/-- On `a ≠ 0`, the literal and polynomially extended series agree. -/
theorem tsum_literalTerm_eq_series (a b q : ℂ) (ha : a ≠ 0) :
    (∑' n : ℕ, literalTerm a b q n) = series a b q := by
  apply tsum_congr
  exact literalTerm_eq_extendedTerm a b q ha

/--
The substituted q-Gauss summand is exactly the polynomial deformation used
above.
-/
theorem qGaussTerm_eq_deformedTerm (a b q : ℂ)
    (ha : a ≠ 0) (hb : b ≠ 0) (hq0 : q ≠ 0) (N n : ℕ) :
    QGauss.term (b * q) (q ^ N) (-a / b) q n =
      deformedTerm a b q N n := by
  have ht : q ^ N ≠ 0 := pow_ne_zero N hq0
  have hinv :
      1 / (-a / b) = -b / a := by
    field_simp [ha, hb]
  have hparameter :
      b * q * q ^ N * (-a / b) = a * (-q * q ^ N) := by
    field_simp [hb]
  have hdeformation :=
    finitePoch_inv_mul_pow_eq_deformation q (q ^ N) ht n
  rw [QGauss.term, deformedTerm, coefficient, hinv, hparameter, mul_pow,
    ← hdeformation]
  simp only [div_eq_mul_inv]
  ring

/-- The substituted q-Gauss series is the deformed series. -/
theorem qGaussSeries_eq_deformedSeries (a b q : ℂ)
    (ha : a ≠ 0) (hb : b ≠ 0) (hq0 : q ≠ 0) (N : ℕ) :
    QGauss.series (b * q) (q ^ N) (-a / b) q =
      deformedSeries a b q N := by
  apply tsum_congr
  exact qGaussTerm_eq_deformedTerm a b q ha hb hq0 N

/--
For all sufficiently large truncation indices, the substituted parameters
satisfy the q-Gauss source domain.
-/
theorem eventually_qGauss_sourceDomain (a b q : ℂ)
    (hq : chapterDomain q) (ha : a ≠ 0) (hb : b ≠ 0)
    (hq0 : q ≠ 0) :
    ∀ᶠ N : ℕ in atTop,
      QGauss.sourceDomain (b * q) (q ^ N) (-a / b) q := by
  have htozero :
      Tendsto (fun N : ℕ => -a * q * q ^ N) atTop (𝓝 0) := by
    simpa using
      (tendsto_const_nhds.mul
        (tendsto_pow_atTop_nhds_zero_of_norm_lt_one hq) :
        Tendsto (fun N : ℕ => (-a * q) * q ^ N)
          atTop (𝓝 ((-a * q) * 0)))
  have hsmall :
      ∀ᶠ N : ℕ in atTop, ‖-a * q * q ^ N‖ < 1 :=
    (tendsto_norm.comp htozero).eventually
      (eventually_lt_nhds (by norm_num : ‖(0 : ℂ)‖ < 1))
  filter_upwards [hsmall] with N hN
  refine ⟨hq, ?_, ?_⟩
  · have hparameter :
        b * q * q ^ N * (-a / b) = -a * q * q ^ N := by
      field_simp [hb]
    simpa [hparameter] using hN
  · exact mul_ne_zero (pow_ne_zero N hq0) (div_ne_zero (neg_ne_zero.mpr ha) hb)

/--
On the nonzero-parameter sublocus, Entry 1.3.2 follows by the limiting
substitution in q-Gauss used by the source.
-/
theorem crossMultiplied_of_ne_zero (a b q : ℂ)
    (hq : chapterDomain q) (ha : a ≠ 0) (hb0 : b ≠ 0)
    (hq0 : q ≠ 0) (hb : DenominatorAdmissible b q) :
    qPochhammerInfinity (-a * q) q =
      qPochhammerInfinity (b * q) q * series a b q := by
  have hsource :=
    eventually_qGauss_sourceDomain a b q hq ha hb0 hq0
  have hequality :
      ∀ᶠ N : ℕ in atTop,
        qPochhammerInfinity (-a * q) q *
            qPochhammerInfinity (b * q ^ (N + 1)) q =
          qPochhammerInfinity (b * q) q *
            qPochhammerInfinity (-a * q ^ (N + 1)) q *
              deformedSeries a b q N := by
    filter_upwards [hsource] with N hsourceN
    have hcross :=
      QGauss.crossMultiplied (b * q) (q ^ N) (-a / b) q hsourceN hb
    rw [QGauss.crossMultipliedStatement,
      qGaussSeries_eq_deformedSeries a b q ha hb0 hq0 N] at hcross
    have hac : b * q * (-a / b) = -a * q := by
      field_simp [hb0]
    have hab : b * q * q ^ N = b * q ^ (N + 1) := by
      rw [pow_succ']
      ring
    have habc :
        b * q * q ^ N * (-a / b) = -a * q ^ (N + 1) := by
      field_simp [hb0]
      rw [pow_succ']
    have habc' :
        b * (q ^ (N + 1) * (-a / b)) = -a * q ^ (N + 1) := by
      field_simp [hb0]
    simpa [hac, hab, habc, habc', mul_assoc] using hcross
  have hleft :
      Tendsto
        (fun N : ℕ =>
          qPochhammerInfinity (-a * q) q *
            qPochhammerInfinity (b * q ^ (N + 1)) q)
        atTop (𝓝 (qPochhammerInfinity (-a * q) q)) := by
    have ht :=
      tendsto_qPochhammerInfinity_parameter_qpow (b * q) q hq
    have hrewrite (N : ℕ) :
        b * q ^ (N + 1) = (b * q) * q ^ N := by
      rw [pow_succ']
      ring
    simpa [hrewrite] using tendsto_const_nhds.mul ht
  have hseries :
      Tendsto (deformedSeries a b q) atTop (𝓝 (series a b q)) := by
    simpa [tsum_literalTerm_eq_series a b q ha] using
      tendsto_deformedSeries a b q hq hb
  have hright :
      Tendsto
        (fun N : ℕ =>
          qPochhammerInfinity (b * q) q *
            qPochhammerInfinity (-a * q ^ (N + 1)) q *
              deformedSeries a b q N)
        atTop
        (𝓝 (qPochhammerInfinity (b * q) q * series a b q)) := by
    have ht :=
      tendsto_qPochhammerInfinity_parameter_qpow (-a * q) q hq
    have hrewrite (N : ℕ) :
        -a * q ^ (N + 1) = (-a * q) * q ^ N := by
      rw [pow_succ']
      ring
    simpa [hrewrite, mul_assoc] using
      (tendsto_const_nhds.mul ht).mul hseries
  exact tendsto_nhds_unique (hleft.congr' hequality) hright

/-! ## Boundary parameters -/

/-- At zero base, every positive-index extended summand vanishes. -/
theorem extendedTerm_q_zero_succ (a b : ℂ) (n : ℕ) :
    extendedTerm a b 0 (n + 1) = 0 := by
  rw [extendedTerm, RNotesQseries.triangular_succ, pow_add]
  simp

/-- The extended series has value one at zero base. -/
@[simp] theorem series_q_zero (a b : ℂ) :
    series a b 0 = 1 := by
  rw [series, tsum_eq_single 0]
  · simp [extendedTerm, scaledFinitePoch]
  · intro n hn
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
    exact extendedTerm_q_zero_succ a b n

/--
If `‖b‖ ≤ 1`, each polynomial numerator is bounded by
`(‖a‖ + 1)^n`.
-/
theorem norm_scaledFinitePoch_le (a b q : ℂ)
    (hq : chapterDomain q) (hb : ‖b‖ ≤ 1) (n : ℕ) :
    ‖scaledFinitePoch a b q n‖ ≤ (‖a‖ + 1) ^ n := by
  induction n with
  | zero =>
      simp [scaledFinitePoch]
  | succ n ih =>
      have hqpow : ‖q‖ ^ n ≤ 1 :=
        pow_le_one₀ (norm_nonneg q) hq.le
      have hfactor : ‖a + b * q ^ n‖ ≤ ‖a‖ + 1 := by
        calc
          ‖a + b * q ^ n‖ ≤ ‖a‖ + ‖b * q ^ n‖ := norm_add_le _ _
          _ = ‖a‖ + ‖b‖ * ‖q‖ ^ n := by rw [norm_mul, norm_pow]
          _ ≤ ‖a‖ + 1 := by
            gcongr
            calc
              ‖b‖ * ‖q‖ ^ n ≤ 1 * 1 :=
                mul_le_mul hb hqpow (pow_nonneg (norm_nonneg q) n)
                  zero_le_one
              _ = 1 := by ring
      rw [scaledFinitePoch_succ, norm_mul, pow_succ]
      exact mul_le_mul ih hfactor (norm_nonneg _)
        (pow_nonneg (by positivity) n)

/-- For fixed length, the polynomial numerator is continuous along `b=q^N`. -/
theorem tendsto_scaledFinitePoch_b_qpow (a q : ℂ)
    (hq : chapterDomain q) (n : ℕ) :
    Tendsto (fun N : ℕ => scaledFinitePoch a (q ^ N) q n)
      atTop (𝓝 (scaledFinitePoch a 0 q n)) := by
  unfold scaledFinitePoch
  apply tendsto_finset_prod (Finset.range n)
  intro k _hk
  have hqpow : Tendsto (fun N : ℕ => q ^ N) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_norm_lt_one hq
  simpa using tendsto_const_nhds.add (hqpow.mul_const (q ^ k))

/--
The extended series is continuous when `b=q^N` tends to zero.  Uniform
control of both denominator families and a quadratic theta majorant justify
the passage through the sum.
-/
theorem tendsto_series_b_qpow (a q : ℂ) (hq : chapterDomain q) :
    Tendsto (fun N : ℕ => series a (q ^ N) q)
      atTop (𝓝 (series a 0 q)) := by
  have heuler : QGauss.DenominatorAdmissible q q :=
    fun n => finiteEulerPochhammer_ne_zero q hq n
  obtain ⟨D, hD_nonneg, hD⟩ :=
    QGauss.exists_shiftedDenominator_inv_norm_bound q q hq heuler
  let c : ℂ := ((‖a‖ + 1 : ℝ) : ℂ) * q
  have hbound :
      Summable (fun n : ℕ => (D * D) * ‖thetaNatTerm c q n‖) :=
    (summable_thetaNatTerm c q hq).norm.mul_left (D * D)
  have hc_norm : ‖c‖ = (‖a‖ + 1) * ‖q‖ := by
    dsimp [c]
    rw [norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (by positivity : 0 ≤ ‖a‖ + 1)]
  have htheta (n : ℕ) :
      (‖a‖ + 1) ^ n * ‖q ^ RNotesQseries.triangular n‖ =
        ‖thetaNatTerm c q n‖ := by
    simp only [thetaNatTerm, norm_mul, norm_pow, hc_norm,
      RNotesQseries.triangular,
      RNotes.forward_triangular_eq_choose_add, pow_add]
    rw [mul_pow]
    ring
  have hdominated :
      ∀ᶠ N : ℕ in atTop, ∀ n : ℕ,
        ‖extendedTerm a (q ^ N) q n‖ ≤
          (D * D) * ‖thetaNatTerm c q n‖ := by
    exact Eventually.of_forall fun N n => by
      have hqN : ‖q ^ N‖ ≤ 1 := by
        rw [norm_pow]
        exact pow_le_one₀ (norm_nonneg q) hq.le
      have hscaled :=
        norm_scaledFinitePoch_le a (q ^ N) q hq hqN n
      have hfirst : ‖(RNotes.Upstream.finiteQPoch q q n)⁻¹‖ ≤ D := by
        simpa using hD 0 n
      have hsecond :
          ‖(RNotes.Upstream.finiteQPoch (q ^ N * q) q n)⁻¹‖ ≤ D := by
        simpa [mul_comm] using hD N n
      rw [extendedTerm, div_eq_mul_inv, mul_inv_rev,
        norm_mul, norm_mul, norm_mul]
      calc
        ‖scaledFinitePoch a (q ^ N) q n‖ *
              ‖q ^ RNotesQseries.triangular n‖ *
              (‖(RNotes.Upstream.finiteQPoch (q ^ N * q) q n)⁻¹‖ *
                ‖(RNotes.Upstream.finiteQPoch q q n)⁻¹‖) ≤
            ((‖a‖ + 1) ^ n *
              ‖q ^ RNotesQseries.triangular n‖) * (D * D) := by
          gcongr
        _ = (D * D) * ‖thetaNatTerm c q n‖ := by
          rw [htheta]
          ring
  have hpointwise (n : ℕ) :
      Tendsto (fun N : ℕ => extendedTerm a (q ^ N) q n)
        atTop (𝓝 (extendedTerm a 0 q n)) := by
    have hscaled := tendsto_scaledFinitePoch_b_qpow a q hq n
    have hden :=
      tendsto_finiteQPoch_parameter_qpow q q hq n
    have hconst :
        Tendsto
          (fun _ : ℕ =>
            q ^ RNotesQseries.triangular n /
              RNotes.Upstream.finiteQPoch q q n)
          atTop
          (𝓝
            (q ^ RNotesQseries.triangular n /
              RNotes.Upstream.finiteQPoch q q n)) :=
      tendsto_const_nhds
    have ht := (hscaled.mul hconst).div hden one_ne_zero
    have hterm (N : ℕ) :
        scaledFinitePoch a (q ^ N) q n *
              (q ^ RNotesQseries.triangular n /
                RNotes.Upstream.finiteQPoch q q n) /
              RNotes.Upstream.finiteQPoch (q * q ^ N) q n =
            extendedTerm a (q ^ N) q n := by
      simp [extendedTerm, div_eq_mul_inv, mul_comm, mul_assoc]
    have ht' :
        Tendsto (fun N : ℕ => extendedTerm a (q ^ N) q n)
          atTop
          (𝓝
            (scaledFinitePoch a 0 q n *
              (q ^ RNotesQseries.triangular n /
                RNotes.Upstream.finiteQPoch q q n) / 1)) :=
      ht.congr' (Eventually.of_forall hterm)
    have hlimit :
        scaledFinitePoch a 0 q n *
              (q ^ RNotesQseries.triangular n /
                RNotes.Upstream.finiteQPoch q q n) / 1 =
            extendedTerm a 0 q n := by
      simp [extendedTerm, div_eq_mul_inv, mul_comm, mul_assoc]
    rw [hlimit] at ht'
    exact ht'
  have ht :=
    tendsto_tsum_of_dominated_convergence hbound hpointwise hdominated
  simpa [series] using ht

/-- The shifted Euler denominators used to approach `b=0` are admissible. -/
theorem denominatorAdmissible_qpow (q : ℂ) (hq : chapterDomain q)
    (N : ℕ) :
    DenominatorAdmissible (q ^ N) q := by
  intro n
  apply finiteQPoch_ne_zero_of_factors
  intro k
  rw [qPochhammerFactor]
  apply sub_ne_zero.mpr
  intro hfactor
  have hnorm : ‖q‖ ^ (N + 1 + k) = 1 := by
    rw [← norm_pow]
    have hpower :
        q ^ (N + 1 + k) = q ^ N * q * q ^ k := by
      rw [pow_add, pow_add]
      ring
    rw [hpower, ← hfactor]
    simp
  have hlt : ‖q‖ ^ (N + 1 + k) < 1 :=
    pow_lt_one₀ (norm_nonneg q) hq (by omega)
  exact (ne_of_lt hlt) hnorm

/--
The denominator-cleared identity also holds at `b=0`, by continuity from the
admissible sequence `b=q^N`.
-/
theorem crossMultiplied_b_zero (a q : ℂ)
    (hq : chapterDomain q) (ha : a ≠ 0) (hq0 : q ≠ 0) :
    qPochhammerInfinity (-a * q) q =
      qPochhammerInfinity (0 * q) q * series a 0 q := by
  have hequality (N : ℕ) :
      qPochhammerInfinity (-a * q) q =
        qPochhammerInfinity (q ^ N * q) q * series a (q ^ N) q :=
    crossMultiplied_of_ne_zero a (q ^ N) q hq ha
      (pow_ne_zero N hq0) hq0 (denominatorAdmissible_qpow q hq N)
  have hright :
      Tendsto
        (fun N : ℕ =>
          qPochhammerInfinity (q ^ N * q) q * series a (q ^ N) q)
        atTop (𝓝 (series a 0 q)) := by
    have hp :=
      tendsto_qPochhammerInfinity_parameter_qpow q q hq
    simpa [mul_comm] using hp.mul (tendsto_series_b_qpow a q hq)
  have hleft :
      Tendsto (fun _ : ℕ => qPochhammerInfinity (-a * q) q)
        atTop (𝓝 (qPochhammerInfinity (-a * q) q)) :=
    tendsto_const_nhds
  have hvalue :=
    tendsto_nhds_unique (hleft.congr' (Eventually.of_forall hequality)) hright
  simpa [qPochhammerInfinity, qPochhammerFactor] using hvalue

/-- Denominator-cleared statement of Entry 1.3.2. -/
noncomputable def crossMultipliedStatement (a b q : ℂ) : Prop :=
  qPochhammerInfinity (-a * q) q =
    qPochhammerInfinity (b * q) q * series a b q

/--
The denominator-cleared identity holds wherever the literal source summand
is defined: `a ≠ 0`, `‖q‖ < 1`, and all finite `(b*q;q)_n`
denominators are nonzero.
-/
theorem crossMultiplied (a b q : ℂ)
    (hq : chapterDomain q) (ha : a ≠ 0)
    (hb : DenominatorAdmissible b q) :
    crossMultipliedStatement a b q := by
  rw [crossMultipliedStatement]
  by_cases hq0 : q = 0
  · subst q
    simp [series_q_zero, qPochhammerInfinity, qPochhammerFactor]
  by_cases hb0 : b = 0
  · subst b
    exact crossMultiplied_b_zero a q hq ha hq0
  · exact crossMultiplied_of_ne_zero a b q hq ha hb0 hq0 hb

/--
On the admissible domain, the inverse product of the two finite denominators
is uniformly bounded.
-/
theorem exists_denominatorCoefficient_norm_bound (b q : ℂ)
    (hq : chapterDomain q) (hb : DenominatorAdmissible b q) :
    ∃ C : ℝ, 0 < C ∧
      ∀ n : ℕ, ‖denominatorCoefficient b q n‖ ≤ C := by
  have hbInfinity :
      qPochhammerInfinity (b * q) q ≠ 0 :=
    qPochhammerInfinity_ne_zero_of_finiteQPoch (b * q) q hq hb
  have hdenominator :
      Tendsto (denominatorCoefficient b q) atTop
        (𝓝
          (qPochhammerInfinity q q *
            qPochhammerInfinity (b * q) q)⁻¹) := by
    apply
      ((tendsto_finiteQPoch_atTop q q hq).mul
        (tendsto_finiteQPoch_atTop (b * q) q hq)).inv₀
    exact mul_ne_zero (eulerPochhammerInfinity_ne_zero q hq) hbInfinity
  obtain ⟨C, hC_pos, hC⟩ :=
    (Metric.isBounded_range_of_tendsto
      (denominatorCoefficient b q) hdenominator).exists_pos_norm_le
  exact ⟨C, hC_pos, fun n => hC _ ⟨n, rfl⟩⟩







/--
When `‖a‖ ≤ 1`, the polynomial numerator is bounded by
`(1 + ‖b‖)^n`.
-/
theorem norm_scaledFinitePoch_le_of_norm_a_le_one (a b q : ℂ)
    (hq : chapterDomain q) (ha : ‖a‖ ≤ 1) (n : ℕ) :
    ‖scaledFinitePoch a b q n‖ ≤ (1 + ‖b‖) ^ n := by
  induction n with
  | zero =>
      simp [scaledFinitePoch]
  | succ n ih =>
      have hqpow : ‖q‖ ^ n ≤ 1 :=
        pow_le_one₀ (norm_nonneg q) hq.le
      have hfactor : ‖a + b * q ^ n‖ ≤ 1 + ‖b‖ := by
        calc
          ‖a + b * q ^ n‖ ≤ ‖a‖ + ‖b * q ^ n‖ := norm_add_le _ _
          _ = ‖a‖ + ‖b‖ * ‖q‖ ^ n := by rw [norm_mul, norm_pow]
          _ ≤ 1 + ‖b‖ := by
            gcongr
            exact mul_le_of_le_one_right (norm_nonneg b) hqpow
      rw [scaledFinitePoch_succ, norm_mul, pow_succ]
      exact mul_le_mul ih hfactor (norm_nonneg _)
        (pow_nonneg (by positivity) n)

/-- For fixed length, the polynomial numerator is continuous along `a=q^N`. -/
theorem tendsto_scaledFinitePoch_a_qpow (b q : ℂ)
    (hq : chapterDomain q) (n : ℕ) :
    Tendsto (fun N : ℕ => scaledFinitePoch (q ^ N) b q n)
      atTop (𝓝 (scaledFinitePoch 0 b q n)) := by
  unfold scaledFinitePoch
  apply tendsto_finset_prod (Finset.range n)
  intro k _hk
  have hqpow : Tendsto (fun N : ℕ => q ^ N) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_norm_lt_one hq
  simpa using hqpow.add_const (b * q ^ k)

/--
The polynomially extended series is continuous when `a=q^N` tends to zero.
-/
theorem tendsto_series_a_qpow (b q : ℂ)
    (hq : chapterDomain q) (hb : DenominatorAdmissible b q) :
    Tendsto (fun N : ℕ => series (q ^ N) b q)
      atTop (𝓝 (series 0 b q)) := by
  obtain ⟨C, hC_pos, hC⟩ :=
    exists_denominatorCoefficient_norm_bound b q hq hb
  let c : ℂ := ((1 + ‖b‖ : ℝ) : ℂ) * q
  have hbound :
      Summable (fun n : ℕ => C * ‖thetaNatTerm c q n‖) :=
    (summable_thetaNatTerm c q hq).norm.mul_left C
  have hc_norm : ‖c‖ = (1 + ‖b‖) * ‖q‖ := by
    dsimp [c]
    rw [norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (by positivity : 0 ≤ 1 + ‖b‖)]
  have htheta (n : ℕ) :
      (1 + ‖b‖) ^ n * ‖q ^ RNotesQseries.triangular n‖ =
        ‖thetaNatTerm c q n‖ := by
    simp only [thetaNatTerm, norm_mul, norm_pow, hc_norm,
      RNotesQseries.triangular,
      RNotes.forward_triangular_eq_choose_add, pow_add]
    rw [mul_pow]
    ring
  have hdominated :
      ∀ᶠ N : ℕ in atTop, ∀ n : ℕ,
        ‖extendedTerm (q ^ N) b q n‖ ≤
          C * ‖thetaNatTerm c q n‖ := by
    exact Eventually.of_forall fun N n => by
      have hqN : ‖q ^ N‖ ≤ 1 := by
        rw [norm_pow]
        exact pow_le_one₀ (norm_nonneg q) hq.le
      have hscaled :=
        norm_scaledFinitePoch_le_of_norm_a_le_one
          (q ^ N) b q hq hqN n
      rw [extendedTerm, div_eq_mul_inv, norm_mul, norm_mul]
      change
        ‖scaledFinitePoch (q ^ N) b q n‖ *
            ‖q ^ RNotesQseries.triangular n‖ *
              ‖denominatorCoefficient b q n‖ ≤
          C * ‖thetaNatTerm c q n‖
      calc
        ‖scaledFinitePoch (q ^ N) b q n‖ *
              ‖q ^ RNotesQseries.triangular n‖ *
              ‖denominatorCoefficient b q n‖ ≤
            ((1 + ‖b‖) ^ n *
              ‖q ^ RNotesQseries.triangular n‖) * C := by
          gcongr
          exact hC n
        _ = C * ‖thetaNatTerm c q n‖ := by
          rw [htheta]
          ring
  have hpointwise (n : ℕ) :
      Tendsto (fun N : ℕ => extendedTerm (q ^ N) b q n)
        atTop (𝓝 (extendedTerm 0 b q n)) := by
    have hscaled := tendsto_scaledFinitePoch_a_qpow b q hq n
    have hconstant :
        Tendsto
          (fun _ : ℕ =>
            q ^ RNotesQseries.triangular n /
              (RNotes.Upstream.finiteQPoch q q n *
                RNotes.Upstream.finiteQPoch (b * q) q n))
          atTop
          (𝓝
            (q ^ RNotesQseries.triangular n /
              (RNotes.Upstream.finiteQPoch q q n *
                RNotes.Upstream.finiteQPoch (b * q) q n))) :=
      tendsto_const_nhds
    have ht := hscaled.mul hconstant
    have hlimit :
        extendedTerm 0 b q n =
          scaledFinitePoch 0 b q n *
            (q ^ RNotesQseries.triangular n /
              (RNotes.Upstream.finiteQPoch q q n *
                RNotes.Upstream.finiteQPoch (b * q) q n)) := by
      unfold extendedTerm
      ring
    rw [hlimit]
    apply ht.congr'
    filter_upwards with N
    unfold extendedTerm
    ring
  have ht :=
    tendsto_tsum_of_dominated_convergence hbound hpointwise hdominated
  simpa [series] using ht

/--
The polynomial continuation supplies the removable value at the source's
undefined parameter `a=0`.
-/
theorem removableExtension (a b q : ℂ)
    (hq : chapterDomain q) (hb : DenominatorAdmissible b q) :
    crossMultipliedStatement a b q := by
  by_cases ha : a = 0
  · subst a
    rw [crossMultipliedStatement]
    by_cases hq0 : q = 0
    · subst q
      simp [series_q_zero, qPochhammerInfinity, qPochhammerFactor]
    · have hequality (N : ℕ) :
          qPochhammerInfinity (-(q ^ N) * q) q =
            qPochhammerInfinity (b * q) q * series (q ^ N) b q := by
          simpa [crossMultipliedStatement, neg_mul] using
            crossMultiplied (q ^ N) b q hq
            (pow_ne_zero N hq0) hb
      have hleft :
          Tendsto
            (fun N : ℕ => qPochhammerInfinity (-(q ^ N) * q) q)
            atTop (𝓝 1) := by
        have hp :=
          tendsto_qPochhammerInfinity_parameter_qpow (-q) q hq
        have hrewrite (N : ℕ) :
            -(q ^ N) * q = (-q) * q ^ N := by ring
        simpa [hrewrite] using hp
      have hright :
          Tendsto
            (fun N : ℕ =>
              qPochhammerInfinity (b * q) q * series (q ^ N) b q)
            atTop
            (𝓝 (qPochhammerInfinity (b * q) q * series 0 b q)) :=
        tendsto_const_nhds.mul (tendsto_series_a_qpow b q hq hb)
      have hvalue :=
        tendsto_nhds_unique
          (hleft.congr' (Eventually.of_forall hequality)) hright
      simpa [qPochhammerInfinity, qPochhammerFactor] using hvalue
  · exact crossMultiplied a b q hq ha hb









end RNotes.PartII.Chapter01.Entry_1_3_2

end

section
set_option autoImplicit true
set_option relaxedAutoImplicit true

/-!
# Part II, Entry 1.4.3

The source sets `h = 2`, `C = 0`, and `t = τ` in Theorem 1.2.1, replaces
`A` by `b*q/τ` and `B` by `a*q`, and lets `τ → 0`.

This file carries out that limit along an explicit nonzero geometric sequence.
Both transformed series are handled by dominated convergence.  The cases
`q = 0` and `a = 0`, where the internal Heine parameter `B` vanishes, are
then closed directly and by continuity, respectively.
-/

namespace RNotes.PartII.Chapter01.Entry_1_4_3

open RNotes
open Filter
open scoped Topology















/-! ## Basic analytic consequences -/







/-! ## The polynomial Heine deformation -/























/-! ## Uniform coefficient bounds -/













/-! ## A uniformly small nonzero auxiliary parameter -/



























/-! ## Dominated convergence for the two deformed series -/

























/-! ## Heine specialization and the nondegenerate limit -/







/-! ## Absolute convergence of the source series -/







/-! ## The zero-base endpoint -/











/-! ## Continuity at `a = 0` -/



























/-! ## Source relation and capstone theorems -/









end RNotes.PartII.Chapter01.Entry_1_4_3

end

section
set_option autoImplicit true
set_option relaxedAutoImplicit true

/-!
# Part II, Entry 1.4.4

The source sets `h = 2` and `A = 0` in Theorem 1.2.1, lets the parameter
`B` tend to zero, and then sets `t = a*q²` and `C = b*q`.

The proof below realizes `B → 0` along a uniformly small nonzero geometric
sequence.  The two deformed series have geometric majorants, so dominated
convergence gives the source identity.  The endpoint `q = 0` is evaluated
directly.
-/

namespace RNotes.PartII.Chapter01.Entry_1_4_4

open RNotes
open Filter
open scoped Topology















/-! ## Source-domain consequences -/









/-! ## A uniformly small nonzero `B` parameter -/



























/-! ## The two deformed series -/























/-! ## Coefficient bounds and dominated convergence -/

































/-! ## Heine specialization and passage to the limit -/







/-! ## Absolute convergence and the zero-base endpoint -/

















/-! ## Source relation and capstone theorems -/









end RNotes.PartII.Chapter01.Entry_1_4_4

end

section
set_option autoImplicit true
set_option relaxedAutoImplicit true

/-!
# Entire q-series with polynomial q-Pochhammer coefficients

This file supplies the local derivative bounds used for analytic continuation
in the Chapter 1 corollaries.  A finite q-Pochhammer whose parameter depends
linearly on a complex variable is treated as an explicit polynomial.  Its
derivative grows at most exponentially in the truncation length, so a
quadratic q-power makes the resulting function series locally normally
convergent.
-/

namespace RNotes.PartII.Chapter01.EntirePochSeries

open RNotes
open Filter
open scoped Topology









/-! ## A reusable entire finite-Pochhammer series

Many notebook entries contain a series whose `n`th coefficient is a fixed
rapidly decaying weight multiplied by `(z*c;Q)_n`.  The next construction
isolates the common analytic argument: finite q-Pochhammers grow at most
exponentially on compact `z`-disks, while the supplied weight absorbs every
exponential and the extra linear factor arising after differentiation.
-/



















end RNotes.PartII.Chapter01.EntirePochSeries

end

section
set_option autoImplicit true
set_option relaxedAutoImplicit true

/-!
# Part II, Entry 1.4.6

The source first specializes Theorem 1.2.2 and takes a singular parameter
limit.  This splits the source series into even and odd auxiliary series.
It then applies the `h = 2` Heine transformation separately to those two
series.

There is an analytic point hidden by the printed proof: the intermediate
even and odd series converge only when `‖a*q‖ < 1`, whereas the final three
quadratically decaying series converge for every complex `a`.  The local
identity is therefore extended in the parameter `a` by the complex identity
theorem; no divergent intermediate series is assigned a value.
-/

namespace RNotes.PartII.Chapter01.Entry_1_4_6

open RNotes
open Filter
open scoped Topology

/-- The chapter-wide convention `‖q‖ < 1`. -/
def sourceDomain (q : ℂ) : Prop :=
  ‖q‖ < 1

















/-! ## Automatic denominator admissibility -/





/-! ## The limiting parity transformation -/







































































/-! ## Dominated convergence in the singular limit -/













































/-! ## Specialization of Theorem 1.2.2 and passage to the limit -/













/-! ## Equation (1.4.2) on the local convergence disk -/







/-! ## The even Heine branch: equation (1.4.3) -/















































































/-! ## The odd Heine branch: equation (1.4.4) -/







































































































/-! ## Local assembly -/



/-! ## Entire dependence on the parameter -/

/-- Euler's entire series for the varying infinite product. -/
noncomputable def eulerParameterTerm (q a : ℂ) (n : ℕ) : ℂ :=
  a ^ n * q ^ RNotesQseries.triangular n /
    RNotes.Upstream.finiteQPoch q q n

/-- Euler's entire series as a function of its parameter. -/
noncomputable def eulerParameterSeries (q a : ℂ) : ℂ :=
  ∑' n : ℕ, eulerParameterTerm q a n



/-- The polynomial continuation in Entry 1.3.2 reduces to a monomial at `b=0`. -/
theorem scaledFinitePoch_zero_second (a q : ℂ) (n : ℕ) :
    Entry_1_3_2.scaledFinitePoch a 0 q n = a ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [Entry_1_3_2.scaledFinitePoch_succ, ih, pow_succ]
      ring

/-- Euler's series is exactly the varying q-Pochhammer product. -/
theorem eulerParameterSeries_eq_product (q a : ℂ)
    (hq : sourceDomain q) :
    eulerParameterSeries q a = qPochhammerInfinity (-a * q) q := by
  have hden : Entry_1_3_2.DenominatorAdmissible 0 q := by
    intro n
    simp [Entry_1_3_2.finiteQPoch_zero_parameter]
  have hrem := Entry_1_3_2.removableExtension a 0 q hq hden
  have hseries : Entry_1_3_2.series a 0 q = eulerParameterSeries q a := by
    apply tsum_congr
    intro n
    rw [Entry_1_3_2.extendedTerm, eulerParameterTerm,
      scaledFinitePoch_zero_second]
    simp [Entry_1_3_2.finiteQPoch_zero_parameter]
  rw [Entry_1_3_2.crossMultipliedStatement, zero_mul] at hrem
  rw [hseries] at hrem
  simpa [qPochhammerInfinity, qPochhammerFactor] using hrem.symm































/-! ## The zero-base endpoint -/













/-! ## Analytic continuation -/

















end RNotes.PartII.Chapter01.Entry_1_4_6

end

section
set_option autoImplicit true
set_option relaxedAutoImplicit true

/-!
# Polynomial very-well-poised continuation

The quotient `(1-a*Q^(2*k))/(1-a) * (a;Q)_k` has a polynomial continuation
at `a=1`. This leaf records that continuation without importing Watson's
transformation or infinite-product theory.
-/

namespace RNotes.PartII.Chapter03.Entry_3_6_6.Watson

open RNotes







end RNotes.PartII.Chapter03.Entry_3_6_6.Watson

end

section
set_option autoImplicit true
set_option relaxedAutoImplicit true

/-!
# Finite algebra for Entry 4.3.1

This file isolates the elementary finite-product identities needed by the
Bailey-pair certificate. It imports neither Watson's transformation nor
analytic infinite products.
-/

namespace RNotes.PartII.Chapter04.Entry_4_3_1

open RNotes

/-- Reversing a finite q-Pochhammer product. The proof is factorwise and uses
only nonvanishing of the two parameters that are explicitly inverted. -/
theorem finiteQPoch_reverse
    (x q : ℂ) (hx : x ≠ 0) (hq : q ≠ 0) (n : ℕ) :
    Upstream.finiteQPoch (x * q⁻¹ ^ n) q n =
      (-x) ^ n * q⁻¹ ^ (n * (n + 1) / 2) *
        Upstream.finiteQPoch (q / x) q n := by
  rw [finiteQPoch_eq_prod_range,
    ← Finset.prod_range_reflect
      (fun k => 1 - (x * q⁻¹ ^ n) * q ^ k) n]
  rw [finiteQPoch_eq_prod_range]
  have hfactor : ∀ k ∈ Finset.range n,
      1 - (x * q⁻¹ ^ n) * q ^ (n - 1 - k) =
        ((-x) * q⁻¹ ^ (k + 1)) *
          (1 - (q / x) * q ^ k) := by
    intro k hk
    have hklt : k < n := Finset.mem_range.mp hk
    have hkn : k + 1 ≤ n := by omega
    have hsplit : n = (k + 1) + (n - 1 - k) := by omega
    have hcancel :
        q⁻¹ ^ (n - 1 - k) * q ^ (n - 1 - k) = 1 := by
      rw [inv_pow, inv_mul_cancel₀ (pow_ne_zero (n - 1 - k) hq)]
    have hpower :
        q⁻¹ ^ n * q ^ (n - 1 - k) = q⁻¹ ^ (k + 1) := by
      rw [hsplit, pow_add]
      have hexp :
          k + 1 + (n - 1 - k) - 1 - k = n - 1 - k := by
        omega
      rw [hexp, mul_assoc, hcancel, mul_one]
    rw [show x * q⁻¹ ^ n * q ^ (n - 1 - k) =
        x * (q⁻¹ ^ n * q ^ (n - 1 - k)) by ring, hpower]
    rw [pow_succ]
    field_simp [hx, hq]
    have hkinv : q ^ k * q⁻¹ ^ k = 1 := by
      rw [← mul_pow, mul_inv_cancel₀ hq, one_pow]
    simp only [one_div]
    calc
      q - x * q⁻¹ ^ k =
          q * (q ^ k * q⁻¹ ^ k) - x * q⁻¹ ^ k := by
        rw [hkinv]
        ring
      _ = -(q⁻¹ ^ k * (x - q * q ^ k)) := by ring
  calc
    ∏ k ∈ Finset.range n,
        (1 - (x * q⁻¹ ^ n) * q ^ (n - 1 - k)) =
      ∏ k ∈ Finset.range n,
        (((-x) * q⁻¹ ^ (k + 1)) *
          (1 - (q / x) * q ^ k)) := by
      exact Finset.prod_congr rfl hfactor
    _ = (∏ k ∈ Finset.range n, ((-x) * q⁻¹ ^ (k + 1))) *
        ∏ k ∈ Finset.range n, (1 - (q / x) * q ^ k) := by
      rw [Finset.prod_mul_distrib]
    _ = (-x) ^ n * q⁻¹ ^ (n * (n + 1) / 2) *
        ∏ k ∈ Finset.range n, (1 - (q / x) * q ^ k) := by
      rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range,
        Finset.prod_pow_eq_pow_sum]
      congr 2
      congr 1
      calc
        ∑ k ∈ Finset.range n, (k + 1) =
            (∑ k ∈ Finset.range n, k) + n := by
          simp [Finset.sum_add_distrib]
        _ = ∑ k ∈ Finset.range (n + 1), k := by
          rw [Finset.sum_range_succ]
        _ = (n + 1) * n / 2 := Finset.sum_range_id (n + 1)
        _ = n * (n + 1) / 2 := by rw [Nat.mul_comm]









/-! ## Homogeneous fixed-parameter recurrence -/











/-! ## Denominator-free Bailey-pair certificate -/



















/-! ## Polynomial fixed-parameter telescope -/























































/-! ## Unconditional polynomial fixed-parameter telescope -/

















































/-! ## Closure of the fixed-parameter telescope -/







/-! ## Terminating 6phi5 sister master -/

































































/-! The first three instances independently check both carry boundaries and
the first interior transition before the general product normalization. -/











/-! ## Source-specialization arithmetic -/







/-! ### Parity interlacing of the base-q tails -/









/-! ### Fixed summand fronts under the reciprocal specialization -/





/-! ### Fixed summand tails under the reciprocal specialization -/





/-! ### Fixed summand to cleared Bailey summand -/









/-! ### Public denominator-cleared Bailey identities -/



















end RNotes.PartII.Chapter04.Entry_4_3_1

end


/-!
# Prove2Me node `RamanujanLostNotebook.PartI.entry_16_1_5`

Title: Fourier Gaussian integral of two reciprocal products.
Source: G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 16, Entry 16.1.5, p. 368, eq. (16.1.7).
Follows from: `RNotes.PartI.Chapter16.Entry_16_1_5_Proof.entry_16_1_5 (a b m k) (hk : k ≠ 0) (h : ‖a‖ < 1 ∧ ‖b‖ < 1) : Entry_16_1_5.literalStatement a b m k`, statement def `RNotes.PartI.Chapter16.Entry_16_1_5.literalStatement` (display (16.1.7)). The stub imports only the statement module `RNotes.PartI.Chapter16.Entry_16_1_5`; the proof is in `RNotes.PartI.Chapter16.Entry_16_1_5_Proof`, which must be imported.
Difference: the node adds `Integrable f`, nonvanishing of the denominator for every `x`, and `qPochInf (a * b * q) q ≠ 0`; the rnote statement has none of them.
Difference: rnote writes the nome as `Complex.exp (-2 * (k : ℂ) ^ 2)` and other exponentials as `Complex.exp` of complex arguments; the node uses casts of `Real.exp` (equal by `Complex.ofReal_exp` and `push_cast`).
Difference: rnote `qPochhammerInfinity` is the platform `qPochInf` (same product, name only).
-/
open MeasureTheory
open scoped BigOperators
namespace RamanujanLostNotebook.PartI
open RNotes
open RNotes.PartII.Chapter01
open Filter
open scoped Topology ENNReal

private theorem entry1615_qbin_zero (q z : ℂ) (n : ℕ) :
    qBinomialTerm 0 q z n = z ^ n / Upstream.finiteQPoch q q n := by
  rw [qBinomialTerm, qBinomialCoefficient,
    Entry_1_3_2.finiteQPoch_zero_parameter]
  ring

private theorem entry1615_reciprocal (q z : ℂ)
    (hq : ‖q‖ < 1) (hz : ‖z‖ < 1) :
    (∑' n : ℕ, qBinomialTerm 0 q z n) = 1 / qPochInf z q := by
  change qBinomialSeries 0 q z = 1 / qPochhammerInfinity z q
  rw [qBinomialTheorem 0 q z hq hz, zero_mul]
  simp [qPochhammerInfinity, qPochhammerFactor]

private theorem entry1615_meas_product (z : ℝ → ℂ) (q : ℂ)
    (hz : Continuous z) (hq : ‖q‖ < 1) :
    Measurable (fun x => qPochInf (z x) q) := by
  refine measurable_of_tendsto_metrizable
    (f := fun N : ℕ => fun x : ℝ =>
      ∏ j ∈ Finset.range N, (1 - z x * q ^ j)) ?_ ?_
  · intro N
    refine (continuous_finsetProd _ (fun j _ => ?_)).measurable
    exact continuous_const.sub (hz.mul continuous_const)
  · apply tendsto_pi_nhds.2
    intro x
    exact (qPochhammer_converges (z x) q hq).tendsto_prod_nat

private theorem entry1615_gaussian (c : ℂ) :
    (∫ x : ℝ, Complex.exp ((-1 : ℂ) * (x : ℂ) ^ 2 + 2 * c * (x : ℂ) + 0)) =
      (Real.sqrt Real.pi : ℂ) * Complex.exp (c ^ 2) := by
  have hsqrt : (Real.pi : ℂ) ^ (1 / 2 : ℂ) = (Real.sqrt Real.pi : ℂ) := by
    rw [Real.sqrt_eq_rpow, Complex.ofReal_cpow Real.pi_pos.le]
    <;> norm_num
  rw [integral_cexp_quadratic (b := (-1 : ℂ)) (by norm_num) (2 * c) 0]
  rw [show (Real.pi : ℂ) / -(-1 : ℂ) = (Real.pi : ℂ) by norm_num, hsqrt]
  rw [show (0 : ℂ) - (2 * c) ^ 2 / (4 * (-1 : ℂ)) = c ^ 2 by ring]

private noncomputable def entry1615_double (c d q : ℂ) (p : ℕ × ℕ) : ℂ :=
  Entry_1_4_6.eulerParameterTerm q c p.1 *
    Entry_1_4_6.eulerParameterTerm q d p.2 * q⁻¹ ^ (p.1 * p.2)

private theorem entry1615_row (c d q : ℂ) (hq : ‖q‖ < 1) (n : ℕ) :
    (∑' l : ℕ, entry1615_double c d q (n,l)) =
      Entry_1_4_6.eulerParameterTerm q c n *
        qPochhammerInfinity (-(d * q⁻¹ ^ n) * q) q := by
  calc
    (∑' l : ℕ, entry1615_double c d q (n,l)) =
        ∑' l : ℕ, Entry_1_4_6.eulerParameterTerm q c n *
          Entry_1_4_6.eulerParameterTerm q (d * q⁻¹ ^ n) l := by
      apply tsum_congr
      intro l
      dsimp [entry1615_double, Entry_1_4_6.eulerParameterTerm]
      rw [mul_pow, ← pow_mul]
      ring
    _ = Entry_1_4_6.eulerParameterTerm q c n *
        Entry_1_4_6.eulerParameterSeries q (d * q⁻¹ ^ n) := by
      rw [Entry_1_4_6.eulerParameterSeries, tsum_mul_left]
    _ = _ := by rw [Entry_1_4_6.eulerParameterSeries_eq_product q _ hq]

private theorem entry1615_backward (d q : ℂ) (hd : d ≠ 0)
    (hq : ‖q‖ < 1) (hq0 : q ≠ 0) (n : ℕ) :
    qPochhammerInfinity (-(d * q⁻¹ ^ n) * q) q =
      ((d * q) ^ n * q⁻¹ ^ RNotesQseries.triangular n *
        Upstream.finiteQPoch (-1 / d) q n) *
          qPochhammerInfinity (-d * q) q := by
  have hrev := RNotes.PartII.Chapter04.Entry_4_3_1.finiteQPoch_reverse
    (-d * q) q (mul_ne_zero (neg_ne_zero.mpr hd) hq0) hq0 n
  have hquot : q / (-d * q) = -1 / d := by
    field_simp [hd, hq0] <;> ring
  rw [hquot] at hrev
  have hfinite :
      Upstream.finiteQPoch ((-d * q) * q⁻¹ ^ n) q n =
        (d * q) ^ n * q⁻¹ ^ RNotesQseries.triangular n *
          Upstream.finiteQPoch (-1 / d) q n := by
    simpa [RNotesQseries.triangular] using hrev
  have htail : ((-d * q) * q⁻¹ ^ n) * q ^ n = -d * q := by
    rw [mul_assoc, ← mul_pow, inv_mul_cancel₀ hq0, one_pow, mul_one]
  rw [show -(d * q⁻¹ ^ n) * q = (-d * q) * q⁻¹ ^ n by ring]
  rw [qPochhammerInfinity_eq_finite_mul_shift _ q hq n, htail, hfinite]

private theorem entry1615_row_nonzero (c d q : ℂ) (hd : d ≠ 0)
    (hq : ‖q‖ < 1) (hq0 : q ≠ 0) (n : ℕ) :
    (∑' l : ℕ, entry1615_double c d q (n,l)) =
      qBinomialTerm (-1 / d) q (c * d * q) n *
        qPochhammerInfinity (-d * q) q := by
  rw [entry1615_row c d q hq n, entry1615_backward d q hd hq hq0 n]
  have hcancel : q ^ RNotesQseries.triangular n *
      q⁻¹ ^ RNotesQseries.triangular n = 1 := by
    rw [← mul_pow, mul_inv_cancel₀ hq0, one_pow]
  have hcoef :
      Entry_1_4_6.eulerParameterTerm q c n *
        ((d * q) ^ n * q⁻¹ ^ RNotesQseries.triangular n *
          Upstream.finiteQPoch (-1 / d) q n) =
      qBinomialTerm (-1 / d) q (c * d * q) n := by
    unfold Entry_1_4_6.eulerParameterTerm qBinomialTerm qBinomialCoefficient
    calc
      _ = (c ^ n * (d * q) ^ n *
          (q ^ RNotesQseries.triangular n *
            q⁻¹ ^ RNotesQseries.triangular n) *
          Upstream.finiteQPoch (-1 / d) q n) /
          Upstream.finiteQPoch q q n := by ring
      _ = _ := by rw [hcancel]; simp only [mul_pow]; ring
  rw [← mul_assoc, hcoef]

private theorem entry1615_double_product (c d q : ℂ) (hq : ‖q‖ < 1)
    (hq0 : q ≠ 0) (hz : ‖c * d * q‖ < 1)
    (hs : Summable (entry1615_double c d q)) :
    (∑' p : ℕ × ℕ, entry1615_double c d q p) =
      qPochhammerInfinity (-c * q) q * qPochhammerInfinity (-d * q) q /
        qPochhammerInfinity (c * d * q) q := by
  by_cases hd : d = 0
  · subst d
    calc
      (∑' p : ℕ × ℕ, entry1615_double c 0 q p) =
          ∑' n : ℕ, ∑' l : ℕ, entry1615_double c 0 q (n,l) := hs.tsum_prod
      _ = Entry_1_4_6.eulerParameterSeries q c := by
        apply tsum_congr
        intro n
        rw [entry1615_row c 0 q hq n]
        simp [qPochhammerInfinity, qPochhammerFactor]
      _ = _ := by
        rw [Entry_1_4_6.eulerParameterSeries_eq_product q c hq]
        simp [qPochhammerInfinity, qPochhammerFactor]
  · calc
      (∑' p : ℕ × ℕ, entry1615_double c d q p) =
          ∑' n : ℕ, ∑' l : ℕ, entry1615_double c d q (n,l) := hs.tsum_prod
      _ = ∑' n : ℕ, qBinomialTerm (-1 / d) q (c * d * q) n *
          qPochhammerInfinity (-d * q) q :=
        tsum_congr (entry1615_row_nonzero c d q hd hq hq0)
      _ = qBinomialSeries (-1 / d) q (c * d * q) *
          qPochhammerInfinity (-d * q) q := by
        rw [qBinomialSeries, tsum_mul_right]
      _ = _ := by
        rw [qBinomialTheorem (-1 / d) q (c * d * q) hq hz]
        rw [show (-1 / d) * (c * d * q) = -c * q by
          field_simp [hd] <;> ring]
        ring

-- Algebraic normalization of the Gaussian moment, with no complex powers.
private theorem entry1615_weight (m k : ℝ) (n l : ℕ) :
    (Complex.exp (-((k : ℂ) ^ 2))) ^ n *
      (Complex.exp (-((k : ℂ) ^ 2))) ^ l *
      Complex.exp (((m : ℂ) + Complex.I * (k : ℂ) * ((n : ℂ) - (l : ℂ))) ^ 2) =
      Complex.exp ((m : ℂ) ^ 2) *
        (Complex.exp (2 * Complex.I * (k : ℂ) * (m : ℂ))) ^ n *
        (Complex.exp (-(2 * Complex.I * (k : ℂ) * (m : ℂ)))) ^ l *
        (Complex.exp (-2 * (k : ℂ) ^ 2)) ^ RNotesQseries.triangular n *
        (Complex.exp (-2 * (k : ℂ) ^ 2)) ^ RNotesQseries.triangular l *
        (Complex.exp (-2 * (k : ℂ) ^ 2))⁻¹ ^ (n * l) := by
  simp only [← Complex.exp_neg, ← Complex.exp_nat_mul, ← Complex.exp_add]
  apply congrArg Complex.exp
  have hn : (2 : ℂ) * (RNotesQseries.triangular n : ℂ) =
      (n : ℂ) * ((n : ℂ) + 1) := by
    exact_mod_cast RNotesQseries.two_mul_triangular n
  have hl : (2 : ℂ) * (RNotesQseries.triangular l : ℂ) =
      (l : ℂ) * ((l : ℂ) + 1) := by
    exact_mod_cast RNotesQseries.two_mul_triangular l
  push_cast
  linear_combination (k : ℂ) ^ 2 * hn + (k : ℂ) ^ 2 * hl +
    (k : ℂ) ^ 2 * ((n : ℂ) - (l : ℂ)) ^ 2 * Complex.I_sq

end RamanujanLostNotebook.PartI

open RamanujanLostNotebook.PartI
open RNotes
open RNotes.PartII.Chapter01
open Filter
open scoped Topology ENNReal
theorem solution (a b : ℂ) (m k : ℝ) (hk : k ≠ 0)
    (ha : ‖a‖ < 1) (hb : ‖b‖ < 1) :
    let q : ℂ := (Real.exp (-2 * k ^ 2) : ℂ)
    let f : ℝ → ℂ := fun x =>
      (Real.exp (-(x ^ 2) + 2 * m * x) : ℂ) / (qPochInf (a * Complex.exp (-((k : ℂ) ^ 2) + 2 * Complex.I * (k : ℂ) * (x : ℂ))) q * qPochInf (b * Complex.exp (-((k : ℂ) ^ 2) - 2 * Complex.I * (k : ℂ) * (x : ℂ))) q)
    Integrable f ∧ (∀ x : ℝ,
        (qPochInf (a * Complex.exp (-((k : ℂ) ^ 2) + 2 * Complex.I * (k : ℂ) * (x : ℂ))) q *
          qPochInf (b * Complex.exp (-((k : ℂ) ^ 2) - 2 * Complex.I * (k : ℂ) * (x : ℂ))) q) ≠ 0) ∧
      qPochInf (a * b * q) q ≠ 0 ∧
      (∫ x : ℝ, f x) =
        (Real.sqrt Real.pi : ℂ) * (Real.exp (m ^ 2) : ℂ) * qPochInf (-a * Complex.exp (-2 * (k : ℂ) ^ 2 + 2 * Complex.I * (m : ℂ) * (k : ℂ))) q * qPochInf (-b * Complex.exp (-2 * (k : ℂ) ^ 2 - 2 * Complex.I * (m : ℂ) * (k : ℂ))) q / qPochInf (a * b * q) q := by
  classical
  let q : ℂ := (Real.exp (-2 * k ^ 2) : ℂ)
  let t : ℂ := Complex.exp (-((k : ℂ) ^ 2))
  let u : ℝ → ℂ := fun x => Complex.exp (2 * Complex.I * (k : ℂ) * (x : ℂ))
  let v : ℝ → ℂ := fun x => Complex.exp (-(2 * Complex.I * (k : ℂ) * (x : ℂ)))
  let za : ℝ → ℂ := fun x =>
    a * Complex.exp (-((k : ℂ) ^ 2) + 2 * Complex.I * (k : ℂ) * (x : ℂ))
  let zb : ℝ → ℂ := fun x =>
    b * Complex.exp (-((k : ℂ) ^ 2) - 2 * Complex.I * (k : ℂ) * (x : ℂ))
  let g : ℝ → ℂ := fun x => (Real.exp (-(x ^ 2) + 2 * m * x) : ℂ)
  let f : ℝ → ℂ := fun x => g x / (qPochInf (za x) q * qPochInf (zb x) q)
  change Integrable f ∧ (∀ x : ℝ, qPochInf (za x) q * qPochInf (zb x) q ≠ 0) ∧
    qPochInf (a * b * q) q ≠ 0 ∧ (∫ x : ℝ, f x) = _
  let A : ℕ → ℂ := qBinomialTerm 0 q (a * t)
  let B : ℕ → ℂ := qBinomialTerm 0 q (b * t)
  let coeff : ℕ × ℕ → ℂ := fun p => A p.1 * B p.2
  let shift : ℕ × ℕ → ℂ := fun p =>
    (m : ℂ) + Complex.I * (k : ℂ) * ((p.1 : ℂ) - (p.2 : ℂ))
  let T : (ℕ × ℕ) → ℝ → ℂ := fun p x =>
    coeff p * (g x * u x ^ p.1 * v x ^ p.2)
  let c : ℂ := a * u m
  let d : ℂ := b * v m

  have hqe : q = Complex.exp (-2 * (k : ℂ) ^ 2) := by
    dsimp [q]
    rw [Complex.ofReal_exp]
    apply congrArg Complex.exp
    push_cast <;> ring
  have hq0 : q ≠ 0 := by rw [hqe]; exact Complex.exp_ne_zero _
  have hqnorm : ‖q‖ = Real.exp (-2 * k ^ 2) := by
    dsimp [q]
    rw [Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
  have hk2 : 0 < k ^ 2 := sq_pos_of_ne_zero hk
  have hq : ‖q‖ < 1 := by
    rw [hqnorm]
    exact Real.exp_lt_one_iff.mpr (by nlinarith)
  have ht : ‖t‖ < 1 := by
    dsimp [t]
    rw [Complex.norm_exp, Real.exp_lt_one_iff]
    simpa [pow_two, Complex.mul_re, Complex.neg_re] using (neg_lt_zero.mpr hk2)
  have hu (x : ℝ) : ‖u x‖ = 1 := by
    dsimp [u]
    rw [Complex.norm_exp]
    have hre : (2 * Complex.I * (k : ℂ) * (x : ℂ)).re = 0 := by
      norm_num [Complex.mul_re, Complex.mul_im]
    rw [hre, Real.exp_zero]
  have hv (x : ℝ) : ‖v x‖ = 1 := by
    dsimp [v]
    rw [Complex.norm_exp]
    have hre : (-(2 * Complex.I * (k : ℂ) * (x : ℂ))).re = 0 := by
      norm_num [Complex.neg_re, Complex.mul_re, Complex.mul_im]
    rw [hre, Real.exp_zero]
  have hmul {r s : ℂ} (hr : ‖r‖ < 1) (hs : ‖s‖ ≤ 1) : ‖r * s‖ < 1 := by
    rw [norm_mul]
    calc
      ‖r‖ * ‖s‖ ≤ ‖r‖ * 1 := mul_le_mul_of_nonneg_left hs (norm_nonneg r)
      _ < 1 := by simpa only [mul_one] using hr
  have hAt : ‖a * t‖ < 1 := hmul ha ht.le
  have hBt : ‖b * t‖ < 1 := hmul hb ht.le
  have hza (x : ℝ) : za x = (a * t) * u x := by
    dsimp [za, t, u]
    rw [Complex.exp_add]
    ring
  have hzb (x : ℝ) : zb x = (b * t) * v x := by
    dsimp [zb, t, v]
    rw [sub_eq_add_neg, Complex.exp_add]
    ring
  have hza1 (x : ℝ) : ‖za x‖ < 1 := by
    rw [hza]
    exact hmul hAt (hu x).le
  have hzb1 (x : ℝ) : ‖zb x‖ < 1 := by
    rw [hzb]
    exact hmul hBt (hv x).le
  have habq : ‖a * b * q‖ < 1 := hmul (hmul ha hb.le) hq.le
  have hden (x : ℝ) : qPochInf (za x) q * qPochInf (zb x) q ≠ 0 := by
    change qPochhammerInfinity (za x) q * qPochhammerInfinity (zb x) q ≠ 0
    exact mul_ne_zero
      (qPochhammerInfinity_ne_zero_of_norm_lt_one _ _ (hza1 x) hq)
      (qPochhammerInfinity_ne_zero_of_norm_lt_one _ _ (hzb1 x) hq)
  have hdenR : qPochInf (a * b * q) q ≠ 0 :=
    qPochhammerInfinity_ne_zero_of_norm_lt_one _ _ habq hq

  have hpoint (x : ℝ) : f x = ∑' p : ℕ × ℕ, T p x := by
    have hsA := qBinomialSeries_norm_summable 0 q (za x) hq (hza1 x)
    have hsB := qBinomialSeries_norm_summable 0 q (zb x) hq (hzb1 x)
    calc
      f x = g x * ((∑' n : ℕ, qBinomialTerm 0 q (za x) n) *
          (∑' l : ℕ, qBinomialTerm 0 q (zb x) l)) := by
        rw [entry1615_reciprocal q (za x) hq (hza1 x),
          entry1615_reciprocal q (zb x) hq (hzb1 x)]
        dsimp only [f]
        simp only [div_eq_mul_inv, mul_inv_rev, one_mul]
        ring
      _ = g x * (∑' p : ℕ × ℕ,
          qBinomialTerm 0 q (za x) p.1 * qBinomialTerm 0 q (zb x) p.2) := by
        rw [tsum_mul_tsum_of_summable_norm hsA hsB]
      _ = ∑' p : ℕ × ℕ, T p x := by
        rw [← tsum_mul_left]
        apply tsum_congr
        intro p
        dsimp only [T, coeff, A, B]
        simp only [hza, hzb, entry1615_qbin_zero, mul_pow]
        ring
  have hf_eq : f = (fun x : ℝ => ∑' p : ℕ × ℕ, T p x) := funext hpoint
  have hcoeff : Summable (fun p : ℕ × ℕ => ‖coeff p‖) := by
    exact (qBinomialSeries_norm_summable 0 q (a * t) hq hAt).mul_norm
      (qBinomialSeries_norm_summable 0 q (b * t) hq hBt)

  have hTform (p : ℕ × ℕ) (x : ℝ) :
      T p x = coeff p * Complex.exp ((-1 : ℂ) * (x : ℂ) ^ 2 +
        2 * shift p * (x : ℂ) + 0) := by
    dsimp only [T, g, u, v]
    rw [← Complex.exp_nat_mul, ← Complex.exp_nat_mul, Complex.ofReal_exp,
      ← Complex.exp_add, ← Complex.exp_add]
    apply congrArg (fun z : ℂ => coeff p * z)
    apply congrArg Complex.exp
    dsimp [shift]
    push_cast <;> ring
  have hTi (p : ℕ × ℕ) : Integrable (T p) := by
    rw [show T p = (fun x : ℝ => coeff p * Complex.exp ((-1 : ℂ) *
      (x : ℂ) ^ 2 + 2 * shift p * (x : ℂ) + 0)) from funext (hTform p)]
    exact (integrable_cexp_quadratic' (b := (-1 : ℂ))
      (by norm_num) (2 * shift p) 0).const_mul (coeff p)
  have hTnorm (p : ℕ × ℕ) (x : ℝ) :
      ‖T p x‖ = ‖coeff p‖ * Real.exp (-(x ^ 2) + 2 * m * x) := by
    dsimp only [T, g]
    simp only [norm_mul, norm_pow, hu, hv, one_pow, mul_one]
    rw [Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
  have hL1 (p : ℕ × ℕ) :
      (∫ x : ℝ, ‖T p x‖) = ‖coeff p‖ * (∫ x : ℝ, Real.exp (-(x ^ 2) + 2 * m * x)) := by
    simp_rw [hTnorm p]
    rw [integral_const_mul]
  have hsum : Summable (fun p : ℕ × ℕ => ∫ x : ℝ, ‖T p x‖) := by
    simpa only [hL1] using hcoeff.mul_right (∫ x : ℝ, Real.exp (-(x ^ 2) + 2 * m * x))
  have hg : Continuous g := by
    dsimp [g]
    fun_prop
  have hzac : Continuous za := by
    dsimp [za]
    fun_prop
  have hzbc : Continuous zb := by
    dsimp [zb]
    fun_prop
  have hfm : Measurable f :=
    hg.measurable.div ((entry1615_meas_product za q hzac hq).mul
      (entry1615_meas_product zb q hzbc hq))
  have hfint : Integrable f := by
    refine ⟨hfm.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_enorm]
    calc
      (∫⁻ x : ℝ, ‖f x‖ₑ) ≤ ∫⁻ x : ℝ, (∑' p : ℕ × ℕ, ‖T p x‖ₑ) := by
        apply lintegral_mono
        intro x
        change ‖f x‖ₑ ≤ (∑' p : ℕ × ℕ, ‖T p x‖ₑ)
        rw [hpoint x]
        exact enorm_tsum_le_tsum_enorm
      _ = ∑' p : ℕ × ℕ, (∫⁻ x : ℝ, ‖T p x‖ₑ) :=
        lintegral_tsum (fun p => (hTi p).aestronglyMeasurable.enorm)
      _ = ∑' p : ℕ × ℕ, ENNReal.ofReal (∫ x : ℝ, ‖T p x‖) := by
        apply tsum_congr
        intro p
        exact (ofReal_integral_norm_eq_lintegral_enorm (hTi p)).symm
      _ < ∞ := hsum.tsum_ofReal_lt_top

  let K : ℂ := (Real.sqrt Real.pi : ℂ) * (Real.exp (m ^ 2) : ℂ)
  have hbalance (p : ℕ × ℕ) :
      coeff p * Complex.exp (shift p ^ 2) =
        (Real.exp (m ^ 2) : ℂ) * entry1615_double c d q p := by
    rcases p with ⟨n,l⟩
    have hw : t ^ n * t ^ l * Complex.exp (shift (n,l) ^ 2) =
        (Real.exp (m ^ 2) : ℂ) * u m ^ n * v m ^ l *
          q ^ RNotesQseries.triangular n *
          q ^ RNotesQseries.triangular l * q⁻¹ ^ (n * l) := by
      rw [hqe, Complex.ofReal_exp]
      simp only [Complex.ofReal_pow, t, u, v, shift, Prod.fst, Prod.snd]
      exact entry1615_weight m k n l
    calc
      coeff (n,l) * Complex.exp (shift (n,l) ^ 2) =
          (a ^ n * b ^ l /
            (Upstream.finiteQPoch q q n * Upstream.finiteQPoch q q l)) *
            (t ^ n * t ^ l * Complex.exp (shift (n,l) ^ 2)) := by
        dsimp only [coeff, A, B, Prod.fst, Prod.snd]
        simp only [entry1615_qbin_zero, mul_pow]
        ring
      _ = _ := by
        rw [hw]
        dsimp only [entry1615_double, Entry_1_4_6.eulerParameterTerm, c, d,
          Prod.fst, Prod.snd]
        simp only [mul_pow]
        ring
  have hTint (p : ℕ × ℕ) :
      (∫ x : ℝ, T p x) = K * entry1615_double c d q p := by
    simp_rw [hTform p]
    rw [integral_const_mul, entry1615_gaussian]
    calc
      _ = (Real.sqrt Real.pi : ℂ) * (coeff p * Complex.exp (shift p ^ 2)) := by ring
      _ = _ := by rw [hbalance]; dsimp only [K]; ring
  have hK : K ≠ 0 := by
    have h1 : (Real.sqrt Real.pi : ℂ) ≠ 0 := by
      exact_mod_cast (Real.sqrt_pos.2 Real.pi_pos).ne'
    have h2 : (Real.exp (m ^ 2) : ℂ) ≠ 0 := by
      rw [Complex.ofReal_exp]
      exact Complex.exp_ne_zero _
    exact mul_ne_zero h1 h2
  have hint : Summable (fun p : ℕ × ℕ => ∫ x : ℝ, T p x) :=
    hsum.of_norm_bounded (fun p => norm_integral_le_integral_norm _)
  have hdouble : Summable (entry1615_double c d q) := by
    refine (hint.mul_left K⁻¹).congr ?_
    intro p
    rw [hTint, ← mul_assoc, inv_mul_cancel₀ hK, one_mul]

  have hcd : c * d * q = a * b * q := by
    have huv : u m * v m = 1 := by
      dsimp [u, v]
      rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
    calc
      _ = a * b * (u m * v m) * q := by dsimp only [c, d]; ring
      _ = _ := by rw [huv, mul_one]
  have hcparam : -c * q =
      -a * Complex.exp (-2 * (k : ℂ) ^ 2 + 2 * Complex.I * (m : ℂ) * (k : ℂ)) := by
    dsimp only [c, u]
    rw [hqe]
    calc
      _ = -a * (Complex.exp (2 * Complex.I * (k : ℂ) * (m : ℂ)) *
        Complex.exp (-2 * (k : ℂ) ^ 2)) := by ring
      _ = _ := by rw [← Complex.exp_add]; congr 2 <;> ring
  have hdparam : -d * q =
      -b * Complex.exp (-2 * (k : ℂ) ^ 2 - 2 * Complex.I * (m : ℂ) * (k : ℂ)) := by
    dsimp only [d, v]
    rw [hqe]
    calc
      _ = -b * (Complex.exp (-(2 * Complex.I * (k : ℂ) * (m : ℂ))) *
        Complex.exp (-2 * (k : ℂ) ^ 2)) := by ring
      _ = _ := by rw [← Complex.exp_add]; congr 2 <;> ring
  have hz : ‖c * d * q‖ < 1 := by rw [hcd]; exact habq

  refine ⟨hfint, hden, hdenR, ?_⟩
  calc
    (∫ x : ℝ, f x) = ∫ x : ℝ, (∑' p : ℕ × ℕ, T p x) := by rw [hf_eq]
    _ = ∑' p : ℕ × ℕ, (∫ x : ℝ, T p x) :=
      (integral_tsum_of_summable_integral_norm hTi hsum).symm
    _ = ∑' p : ℕ × ℕ, K * entry1615_double c d q p := tsum_congr hTint
    _ = K * (∑' p : ℕ × ℕ, entry1615_double c d q p) := by rw [tsum_mul_left]
    _ = K * (qPochhammerInfinity (-c * q) q * qPochhammerInfinity (-d * q) q /
          qPochhammerInfinity (c * d * q) q) := by
      rw [entry1615_double_product c d q hq hq0 hz hdouble]
    _ = _ := by
      rw [hcparam, hdparam, hcd]
      dsimp only [K, qPochInf, qPochhammerInfinity, qPochhammerFactor]
      ring
