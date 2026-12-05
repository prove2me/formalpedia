-- Prove2me | solution 1 for RamanujanLostNotebook.PartI.entry_11_2_1_a
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-05T02:56:46.926301+00:00
-- url     : https://prove2.me/submissions/47f1726e-a0cb-4f11-8a02-9d4182fcca36

import Definitions.hex_07.hex_a4.Def_RamanujanLostNotebook_PartI_shared_qPoch
import Definitions.hex_c6.hex_5f.Def_RamanujanLostNotebook_PartI_shared_qPochInf
import Definitions.hex_4d.hex_d2.Def_RamanujanLostNotebook_PartI_shared_rrG
import Mathlib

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
# Part I, Chapter 11: statement-first source layer

Source: Andrews--Berndt, printed pages 252--257, one-based PDF pages
256--261, Entries 11.2.1--11.5.1. Candidate IDs are attached to every
author-counted part below. These definitions transcribe the displayed
identities without asserting proofs.
-/

namespace RNotes.PartI.Chapter11

open RNotes
open scoped BigOperators

/-- The finite product `(a;q)_n`, with the source's zero-based factors. -/
def poch (a q : ℂ) (n : ℕ) : ℂ :=
  ∏ j ∈ Finset.range n, (1 - a * q ^ j)

/-- The standing analytic disk used by the chapter's q-series. -/
def printedDomain (q : ℂ) : Prop := ‖q‖ < 1

noncomputable def G (q : ℂ) : ℂ :=
  ∑' n : ℕ, q ^ (n ^ 2) / poch q q n













namespace Entry_11_2_1

/- Source: printed p.252 / PDF p.256, equations (11.2.1)--(11.2.4). -/
/-- `AB-LN-P1-C11-ENTRY-11.02.01-P01`. -/
noncomputable def part01 (q : ℂ) : Prop := printedDomain q →
  (∑' n : ℕ, q ^ (n ^ 2) / poch q q (2 * n)) =
    G (q ^ 4) / qPochhammerInfinity q (q ^ 2)




end Entry_11_2_1

namespace Entry_11_2_2

/- Source: printed pp.252--253 / PDF pp.256--257, equations
(11.2.5)--(11.2.7). -/




end Entry_11_2_2

namespace Entry_11_3

/- Source: printed pp.254--256 / PDF pp.258--260, equations
(11.3.4)--(11.3.10). -/






end Entry_11_3

namespace Entry_11_4_1

/- Source: printed p.256 / PDF p.260, equations (11.4.1)--(11.4.3). -/





end Entry_11_4_1

namespace Entry_11_5_1

/- Source: printed p.257 / PDF p.261, equations (11.5.3)--(11.5.5). -/


/- Equation (11.5.5) is the third display grouped under Entry 11.5.1 in the
modern text, but the current Location Guide candidate expands this entry to
only two author-counted parts. It is retained here without inventing `P03`;
the occurrence/count reconciliation remains pending. -/


end Entry_11_5_1

end RNotes.PartI.Chapter11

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

/-- Gaussian (q-binomial) coefficients, defined recursively as in Chapter 3. -/
def gaussianBinom (q : R) : Nat → Nat → R
  | 0, 0 => 1
  | 0, Nat.succ _ => 0
  | Nat.succ _, 0 => 1
  | Nat.succ n, Nat.succ k =>
      gaussianBinom q n (Nat.succ k) + q ^ (n - k) * gaussianBinom q n k

@[simp] theorem gaussianBinom_zero_right (q : R) (n : Nat) : gaussianBinom q n 0 = 1 := by
  cases n <;> rfl

@[simp] theorem gaussianBinom_zero_left_succ (q : R) (k : Nat) :
    gaussianBinom q 0 (Nat.succ k) = 0 := rfl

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

abbrev finiteQPochhammer {R : Type*} [CommRing R] (q : R) : ℕ → R :=
  RNotesQseries.qPochhammer q

abbrev finiteQPoch {R : Type*} [CommRing R] (a q : R) : ℕ → R :=
  RNotesQseries.qPoch a q

abbrev gaussianBinomial {R : Type*} [CommSemiring R] (q : R) : ℕ → ℕ → R :=
  RNotesQseries.gaussianBinom q

theorem finiteQPoch_zero {R : Type*} [CommRing R] (a q : R) :
    finiteQPoch a q 0 = 1 :=
  RNotesQseries.qPoch_zero a q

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



/-- Two successive factors exposed at once. -/
theorem finiteQPoch_add_two {R : Type*} [CommRing R]
    (a q : R) (n : ℕ) :
    Upstream.finiteQPoch a q (n + 2) =
      Upstream.finiteQPoch a q n *
        (1 - a * q ^ n) * (1 - a * q ^ (n + 1)) := by
  rw [show n + 2 = (n + 1) + 1 by omega,
    Upstream.finiteQPoch_succ, Upstream.finiteQPoch_succ]

/-- A base-q product of even length splits into its even and odd factors. -/
theorem finiteQPoch_even_odd {R : Type*} [CommRing R]
    (a q : R) (n : ℕ) :
    Upstream.finiteQPoch a q (2 * n) =
      Upstream.finiteQPoch a (q ^ 2) n *
        Upstream.finiteQPoch (a * q) (q ^ 2) n := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [show 2 * (n + 1) = 2 * n + 2 by omega,
        finiteQPoch_add_two, ih,
        Upstream.finiteQPoch_succ, Upstream.finiteQPoch_succ]
      simp only [mul_pow, pow_two]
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

/-- If both the product parameter and base lie in the open unit disk, every
finite q-Pochhammer prefix is nonzero.  Indeed, each factor has product norm
strictly below one and therefore cannot equal `1`. -/
theorem finiteQPoch_ne_zero_of_norm_lt_one
    (a q : ℂ) (ha : ‖a‖ < 1) (hq : ‖q‖ < 1) (n : ℕ) :
    Upstream.finiteQPoch a q n ≠ 0 := by
  apply finiteQPoch_ne_zero_of_factors
  intro k
  rw [qPochhammerFactor]
  apply sub_ne_zero.mpr
  intro hfactor
  have hnorm : ‖a‖ * ‖q‖ ^ k = 1 := by
    rw [← norm_pow, ← norm_mul, ← hfactor]
    simp
  have hpow : ‖q‖ ^ k ≤ 1 :=
    pow_le_one₀ (norm_nonneg q) hq.le
  have hlt : ‖a‖ * ‖q‖ ^ k < 1 := by
    calc
      ‖a‖ * ‖q‖ ^ k ≤ ‖a‖ * 1 :=
        mul_le_mul_of_nonneg_left hpow (norm_nonneg a)
      _ = ‖a‖ := by ring
      _ < 1 := ha
  exact (ne_of_lt hlt) hnorm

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

/-- The chapter-wide convention `‖q‖ < 1`. -/
def chapterDomain (q : ℂ) : Prop :=
  ‖q‖ < 1

/--
Every finite prefix of `(a;q)_∞` is nonzero.  This is the analytic
admissibility condition for a q-Pochhammer symbol occurring in a denominator.
-/
def DenominatorAdmissible (a q : ℂ) : Prop :=
  ∀ n : ℕ, RNotes.Upstream.finiteQPoch a q n ≠ 0

/--
The left summand of Theorem 1.2.1 at `h = 2`:
`(a;q²)_n (b;q)_{2n} t^n / ((q²;q²)_n (c;q)_{2n})`.
-/
noncomputable def leftTerm (a b c q t : ℂ) (n : ℕ) : ℂ :=
  RNotes.Upstream.finiteQPoch a (q ^ 2) n *
      RNotes.Upstream.finiteQPoch b q (2 * n) /
    (RNotes.Upstream.finiteQPoch (q ^ 2) (q ^ 2) n *
      RNotes.Upstream.finiteQPoch c q (2 * n)) *
    t ^ n

/-- The series on the left side of the `h = 2` Heine transformation. -/
noncomputable def leftSeries (a b c q t : ℂ) : ℂ :=
  ∑' n : ℕ, leftTerm a b c q t n

/--
The right summand after extracting the four infinite products:
`(c/b;q)_m (t;q²)_m b^m / ((q;q)_m (a*t;q²)_m)`.
-/
noncomputable def rightTerm (a b c q t : ℂ) (m : ℕ) : ℂ :=
  RNotes.Upstream.finiteQPoch (c / b) q m *
      RNotes.Upstream.finiteQPoch t (q ^ 2) m /
    (RNotes.Upstream.finiteQPoch q q m *
      RNotes.Upstream.finiteQPoch (a * t) (q ^ 2) m) *
    b ^ m

/-- The transformed series on the right side of Theorem 1.2.1. -/
noncomputable def rightSeries (a b c q t : ℂ) : ℂ :=
  ∑' m : ℕ, rightTerm a b c q t m

/--
The absolutely convergent double-series term appearing between the two
q-binomial expansions.
-/
noncomputable def doubleTerm (a b c q t : ℂ) (n m : ℕ) : ℂ :=
  qBinomialTerm a (q ^ 2) t n *
    qBinomialTerm (c / b) q (b * (q ^ 2) ^ n) m

/-- Squaring a base of norm less than one preserves the chapter domain. -/
theorem norm_sq_lt_one (q : ℂ) (hq : chapterDomain q) :
    ‖q ^ 2‖ < 1 := by
  rw [norm_pow]
  exact pow_lt_one₀ (norm_nonneg q) hq (by norm_num)

/--
The shifted q-binomial argument `b*(q²)^n` remains in the open unit disk.
-/
theorem norm_mul_sq_pow_lt_one (b q : ℂ)
    (hb : ‖b‖ < 1) (hq : chapterDomain q) (n : ℕ) :
    ‖b * (q ^ 2) ^ n‖ < 1 := by
  rw [norm_mul, norm_pow]
  have hq2le : ‖q ^ 2‖ ^ n ≤ 1 :=
    pow_le_one₀ (norm_nonneg (q ^ 2)) (norm_sq_lt_one q hq).le
  nlinarith [norm_nonneg b, pow_nonneg (norm_nonneg (q ^ 2)) n]

/--
The two presentations of the double-series term agree.  Algebraically this
is the symmetry `q^(2nm) = q^(2mn)` that permits the Fubini interchange.
-/
theorem doubleTerm_rearrange (a b c q t : ℂ) (n m : ℕ) :
    doubleTerm a b c q t n m =
      qBinomialTerm (c / b) q b m *
        qBinomialTerm a (q ^ 2) (t * (q ^ 2) ^ m) n := by
  unfold doubleTerm qBinomialTerm
  rw [mul_pow, mul_pow]
  have hpow : ((q ^ 2) ^ n) ^ m = ((q ^ 2) ^ m) ^ n := by
    have hp (x y : ℕ) :
        ((q ^ 2) ^ x) ^ y = q ^ (2 * (x * y)) := by
      rw [← pow_mul, ← pow_mul]
    calc
      ((q ^ 2) ^ n) ^ m = q ^ (2 * (n * m)) := hp n m
      _ = q ^ (2 * (m * n)) := by rw [Nat.mul_comm n m]
      _ = ((q ^ 2) ^ m) ^ n := (hp m n).symm
  rw [hpow]
  ring

/--
The intermediate double series is absolutely summable when both Heine
arguments `b` and `t` lie in the open unit disk.  Uniform bounds for the two
q-binomial coefficient sequences reduce the estimate to a product of two
geometric series; the mixed factor `q^(2nm)` has norm at most one.
-/
theorem doubleTerm_summable (a b c q t : ℂ)
    (hq : chapterDomain q) (hb : ‖b‖ < 1) (ht : ‖t‖ < 1) :
    Summable (Function.uncurry (doubleTerm a b c q t)) := by
  obtain ⟨Ca, hCa⟩ :=
    exists_qBinomialCoefficient_norm_bound a (q ^ 2) (norm_sq_lt_one q hq)
  obtain ⟨Cc, hCc⟩ :=
    exists_qBinomialCoefficient_norm_bound (c / b) q hq
  have hCa_nonneg : 0 ≤ Ca :=
    (norm_nonneg (qBinomialCoefficient a (q ^ 2) 0)).trans (hCa 0)
  have hCc_nonneg : 0 ≤ Cc :=
    (norm_nonneg (qBinomialCoefficient (c / b) q 0)).trans (hCc 0)
  have hgeomT : Summable (fun n : ℕ => Ca * ‖t‖ ^ n) :=
    (summable_geometric_of_lt_one (norm_nonneg t) ht).mul_left Ca
  have hgeomB : Summable (fun m : ℕ => Cc * ‖b‖ ^ m) :=
    (summable_geometric_of_lt_one (norm_nonneg b) hb).mul_left Cc
  have hmajor :
      Summable (fun p : ℕ × ℕ =>
        (Ca * ‖t‖ ^ p.1) * (Cc * ‖b‖ ^ p.2)) :=
    hgeomT.mul_of_nonneg hgeomB
      (fun n => mul_nonneg hCa_nonneg (pow_nonneg (norm_nonneg t) n))
      (fun m => mul_nonneg hCc_nonneg (pow_nonneg (norm_nonneg b) m))
  refine hmajor.of_norm_bounded ?_
  rintro ⟨n, m⟩
  have hqpow : ‖q ^ 2‖ ^ (n * m) ≤ 1 :=
    pow_le_one₀ (norm_nonneg (q ^ 2)) (norm_sq_lt_one q hq).le
  have hleft :
      ‖qBinomialCoefficient a (q ^ 2) n‖ * ‖t‖ ^ n ≤
        Ca * ‖t‖ ^ n :=
    mul_le_mul_of_nonneg_right (hCa n) (pow_nonneg (norm_nonneg t) n)
  have hright :
      ‖qBinomialCoefficient (c / b) q m‖ * ‖b‖ ^ m *
          ‖q ^ 2‖ ^ (n * m) ≤
        Cc * ‖b‖ ^ m := by
    calc
      _ ≤
          (‖qBinomialCoefficient (c / b) q m‖ * ‖b‖ ^ m) * 1 :=
        mul_le_mul_of_nonneg_left hqpow
          (mul_nonneg (norm_nonneg _) (pow_nonneg (norm_nonneg b) m))
      _ = ‖qBinomialCoefficient (c / b) q m‖ * ‖b‖ ^ m := by ring
      _ ≤ Cc * ‖b‖ ^ m :=
        mul_le_mul_of_nonneg_right (hCc m)
          (pow_nonneg (norm_nonneg b) m)
  calc
    ‖Function.uncurry (doubleTerm a b c q t) (n, m)‖ =
        (‖qBinomialCoefficient a (q ^ 2) n‖ * ‖t‖ ^ n) *
          (‖qBinomialCoefficient (c / b) q m‖ * ‖b‖ ^ m *
            ‖q ^ 2‖ ^ (n * m)) := by
      simp only [Function.uncurry_apply_pair, doubleTerm, qBinomialTerm,
        norm_mul, norm_pow, mul_pow]
      rw [← pow_mul]
      ring
    _ ≤ (Ca * ‖t‖ ^ n) * (Cc * ‖b‖ ^ m) :=
      mul_le_mul hleft hright
        (by positivity)
        (by positivity)

/-! ## First q-binomial expansion -/

/--
After multiplying by `(c;q)_∞`, a left summand becomes the corresponding
outer q-binomial term times the shifted q-binomial series in the second
index.  This is the first product-tail cancellation in Heine's proof.
-/
theorem leftTerm_product_bridge (a b c q t : ℂ)
    (hq : chapterDomain q) (hb : ‖b‖ < 1) (hb0 : b ≠ 0)
    (hc : DenominatorAdmissible c q) (n : ℕ) :
    qPochhammerInfinity c q * leftTerm a b c q t n =
      qPochhammerInfinity b q *
        (qBinomialTerm a (q ^ 2) t n *
          qBinomialSeries (c / b) q (b * (q ^ 2) ^ n)) := by
  have harg := norm_mul_sq_pow_lt_one b q hb hq n
  have hseries :=
    qBinomialTheorem_crossMultiplied
      (c / b) q (b * (q ^ 2) ^ n) hq harg
  have hparameter :
      (c / b) * (b * (q ^ 2) ^ n) = c * (q ^ 2) ^ n := by
    field_simp [hb0]
  rw [hparameter] at hseries
  have hbSplit :=
    qPochhammerInfinity_eq_finite_mul_shift b q hq (2 * n)
  have hcSplit :=
    qPochhammerInfinity_eq_finite_mul_shift c q hq (2 * n)
  rw [pow_mul] at hbSplit hcSplit
  rw [hbSplit, hcSplit]
  unfold leftTerm qBinomialTerm qBinomialCoefficient
  have hcFinite := hc (2 * n)
  have hq2 := norm_sq_lt_one q hq
  have hEuler :=
    finiteEulerPochhammer_ne_zero (q ^ 2) hq2 n
  field_simp [hcFinite, hEuler]
  rw [show (q ^ 2) ^ n * b = b * (q ^ 2) ^ n by ring]
  linear_combination
    -(RNotes.Upstream.finiteQPoch a (q ^ 2) n *
      RNotes.Upstream.finiteQPoch b q (2 * n) * t ^ n) * hseries

/-! ## Second q-binomial expansion -/

/--
After the Fubini interchange, multiplying an inner q-binomial series by
`(t;q²)_∞` converts it to the finite ratio in the transformed summand.  This
is the second product-tail cancellation in Heine's proof.
-/
theorem rightTerm_product_bridge (a b c q t : ℂ)
    (hq : chapterDomain q) (ht : ‖t‖ < 1)
    (hat : DenominatorAdmissible (a * t) (q ^ 2)) (m : ℕ) :
    qPochhammerInfinity t (q ^ 2) *
        (qBinomialTerm (c / b) q b m *
          qBinomialSeries a (q ^ 2) (t * (q ^ 2) ^ m)) =
      qPochhammerInfinity (a * t) (q ^ 2) *
        rightTerm a b c q t m := by
  have hq2 := norm_sq_lt_one q hq
  have harg := norm_mul_sq_pow_lt_one t q ht hq m
  have hseries :=
    qBinomialTheorem_crossMultiplied
      a (q ^ 2) (t * (q ^ 2) ^ m) hq2 harg
  have hparameter :
      a * (t * (q ^ 2) ^ m) = (a * t) * (q ^ 2) ^ m := by
    ring
  rw [hparameter] at hseries
  have htSplit :=
    qPochhammerInfinity_eq_finite_mul_shift t (q ^ 2) hq2 m
  have hatSplit :=
    qPochhammerInfinity_eq_finite_mul_shift (a * t) (q ^ 2) hq2 m
  rw [htSplit, hatSplit]
  unfold rightTerm qBinomialTerm qBinomialCoefficient
  have hatFinite := hat m
  have hatFinite' :
      RNotes.Upstream.finiteQPoch (t * a) (q ^ 2) m ≠ 0 := by
    simpa [mul_comm] using hatFinite
  have hEuler := finiteEulerPochhammer_ne_zero q hq m
  field_simp [hatFinite, hatFinite', hEuler]
  rw [show t * (q ^ 2) ^ m * a = a * t * (q ^ 2) ^ m by ring]
  linear_combination
    (RNotes.Upstream.finiteQPoch (c / b) q m *
      RNotes.Upstream.finiteQPoch t (q ^ 2) m * b ^ m) * hseries

/-! ## Fubini assembly -/

/--
The first q-binomial expansion identifies the product of `(c;q)_∞` with the
left series as `(b;q)_∞` times the row-wise double sum.
-/
theorem left_product_eq_double_sum (a b c q t : ℂ)
    (hq : chapterDomain q) (hb : ‖b‖ < 1) (hb0 : b ≠ 0)
    (hc : DenominatorAdmissible c q) :
    qPochhammerInfinity c q * leftSeries a b c q t =
      qPochhammerInfinity b q *
        ∑' n : ℕ, ∑' m : ℕ, doubleTerm a b c q t n m := by
  calc
    qPochhammerInfinity c q * leftSeries a b c q t =
        ∑' n : ℕ,
          qPochhammerInfinity c q * leftTerm a b c q t n := by
      rw [leftSeries, tsum_mul_left]
    _ = ∑' n : ℕ,
          qPochhammerInfinity b q *
            (∑' m : ℕ, doubleTerm a b c q t n m) := by
      apply tsum_congr
      intro n
      rw [leftTerm_product_bridge a b c q t hq hb hb0 hc n]
      congr 1
      rw [qBinomialSeries, ← tsum_mul_left]
      rfl
    _ = qPochhammerInfinity b q *
          ∑' n : ℕ, ∑' m : ℕ, doubleTerm a b c q t n m := by
      rw [tsum_mul_left]

/--
Absolute summability permits the two q-binomial indices to be interchanged.
-/
theorem double_sum_comm (a b c q t : ℂ)
    (hq : chapterDomain q) (hb : ‖b‖ < 1) (ht : ‖t‖ < 1) :
    (∑' n : ℕ, ∑' m : ℕ, doubleTerm a b c q t n m) =
      ∑' m : ℕ, ∑' n : ℕ, doubleTerm a b c q t n m := by
  exact (doubleTerm_summable a b c q t hq hb ht).tsum_comm.symm

/--
After the Fubini interchange, the second q-binomial expansion turns the
column-wise double sum into `(a*t;q²)_∞` times the transformed series.
-/
theorem double_sum_product_eq_right (a b c q t : ℂ)
    (hq : chapterDomain q) (ht : ‖t‖ < 1)
    (hat : DenominatorAdmissible (a * t) (q ^ 2)) :
    qPochhammerInfinity t (q ^ 2) *
        (∑' m : ℕ, ∑' n : ℕ, doubleTerm a b c q t n m) =
      qPochhammerInfinity (a * t) (q ^ 2) *
        rightSeries a b c q t := by
  calc
    qPochhammerInfinity t (q ^ 2) *
          (∑' m : ℕ, ∑' n : ℕ, doubleTerm a b c q t n m) =
        ∑' m : ℕ,
          qPochhammerInfinity t (q ^ 2) *
            (∑' n : ℕ, doubleTerm a b c q t n m) := by
      rw [tsum_mul_left]
    _ = ∑' m : ℕ,
          qPochhammerInfinity (a * t) (q ^ 2) *
            rightTerm a b c q t m := by
      apply tsum_congr
      intro m
      have hinner :
          (∑' n : ℕ, doubleTerm a b c q t n m) =
            qBinomialTerm (c / b) q b m *
              qBinomialSeries a (q ^ 2) (t * (q ^ 2) ^ m) := by
        calc
          (∑' n : ℕ, doubleTerm a b c q t n m) =
              ∑' n : ℕ,
                qBinomialTerm (c / b) q b m *
                  qBinomialTerm a (q ^ 2) (t * (q ^ 2) ^ m) n := by
            apply tsum_congr
            intro n
            exact doubleTerm_rearrange a b c q t n m
          _ = qBinomialTerm (c / b) q b m *
                qBinomialSeries a (q ^ 2) (t * (q ^ 2) ^ m) := by
            rw [qBinomialSeries, tsum_mul_left]
      rw [hinner,
        rightTerm_product_bridge a b c q t hq ht hat m]
    _ = qPochhammerInfinity (a * t) (q ^ 2) *
          rightSeries a b c q t := by
      rw [rightSeries, tsum_mul_left]

/-! ## The `h = 2` Heine transformation -/

/--
The displayed series on the left of the transformation is absolutely
summable on the explicit analytic domain.
-/
theorem leftSeries_summable (a b c q t : ℂ)
    (hq : chapterDomain q) (hb : ‖b‖ < 1) (hb0 : b ≠ 0)
    (ht : ‖t‖ < 1) (hc : DenominatorAdmissible c q) :
    Summable (leftTerm a b c q t) := by
  have hdouble := doubleTerm_summable a b c q t hq hb ht
  have hrows :
      Summable (fun n : ℕ =>
        qBinomialTerm a (q ^ 2) t n *
          qBinomialSeries (c / b) q (b * (q ^ 2) ^ n)) := by
    apply hdouble.prod.congr
    intro n
    rw [qBinomialSeries, ← tsum_mul_left]
    rfl
  have hcInf :
      qPochhammerInfinity c q ≠ 0 :=
    qPochhammerInfinity_ne_zero_of_finiteQPoch c q hq hc
  have hscaled :=
    hrows.mul_left
      ((qPochhammerInfinity c q)⁻¹ * qPochhammerInfinity b q)
  apply hscaled.congr
  intro n
  have hbridge :=
    leftTerm_product_bridge a b c q t hq hb hb0 hc n
  field_simp [hcInf]
  linear_combination -hbridge

/--
The transformed series is absolutely summable when its finite
`(a*t;q²)_m` denominators are admissible.
-/
theorem rightSeries_summable (a b c q t : ℂ)
    (hq : chapterDomain q) (hb : ‖b‖ < 1) (ht : ‖t‖ < 1)
    (hat : DenominatorAdmissible (a * t) (q ^ 2)) :
    Summable (rightTerm a b c q t) := by
  have hdouble := doubleTerm_summable a b c q t hq hb ht
  have hcolumns :
      Summable (fun m : ℕ =>
        ∑' n : ℕ, doubleTerm a b c q t n m) := by
    simpa [Function.comp_def] using hdouble.prod_symm.prod
  have hinner :
      Summable (fun m : ℕ =>
        qBinomialTerm (c / b) q b m *
          qBinomialSeries a (q ^ 2) (t * (q ^ 2) ^ m)) := by
    apply hcolumns.congr
    intro m
    calc
      (∑' n : ℕ, doubleTerm a b c q t n m) =
          ∑' n : ℕ,
            qBinomialTerm (c / b) q b m *
              qBinomialTerm a (q ^ 2) (t * (q ^ 2) ^ m) n := by
        apply tsum_congr
        intro n
        exact doubleTerm_rearrange a b c q t n m
      _ = qBinomialTerm (c / b) q b m *
            qBinomialSeries a (q ^ 2) (t * (q ^ 2) ^ m) := by
        rw [qBinomialSeries, tsum_mul_left]
  have hatInf :
      qPochhammerInfinity (a * t) (q ^ 2) ≠ 0 :=
    qPochhammerInfinity_ne_zero_of_finiteQPoch
      (a * t) (q ^ 2) (norm_sq_lt_one q hq) hat
  have hscaled :=
    hinner.mul_left
      ((qPochhammerInfinity (a * t) (q ^ 2))⁻¹ *
        qPochhammerInfinity t (q ^ 2))
  apply hscaled.congr
  intro m
  have hbridge :=
    rightTerm_product_bridge a b c q t hq ht hat m
  field_simp [hatInf]
  linear_combination hbridge

/--
The denominator-cleared analytic `h = 2` Heine transformation.  It is the
reusable engine behind the first family of corollaries in Part II, Chapter 1.
The finite denominator assumptions are precisely those used by the displayed
summands; all infinite-product factors remain on the cleared sides.
-/
theorem transformation_crossMultiplied (a b c q t : ℂ)
    (hq : chapterDomain q) (hb : ‖b‖ < 1) (hb0 : b ≠ 0)
    (ht : ‖t‖ < 1)
    (hc : DenominatorAdmissible c q)
    (hat : DenominatorAdmissible (a * t) (q ^ 2)) :
    qPochhammerInfinity c q * qPochhammerInfinity t (q ^ 2) *
        leftSeries a b c q t =
      qPochhammerInfinity b q *
        qPochhammerInfinity (a * t) (q ^ 2) *
        rightSeries a b c q t := by
  have hleft := left_product_eq_double_sum a b c q t hq hb hb0 hc
  have hcomm := double_sum_comm a b c q t hq hb ht
  have hright := double_sum_product_eq_right a b c q t hq ht hat
  calc
    qPochhammerInfinity c q * qPochhammerInfinity t (q ^ 2) *
          leftSeries a b c q t =
        qPochhammerInfinity t (q ^ 2) *
          (qPochhammerInfinity c q * leftSeries a b c q t) := by ring
    _ = qPochhammerInfinity t (q ^ 2) *
          (qPochhammerInfinity b q *
            ∑' n : ℕ, ∑' m : ℕ, doubleTerm a b c q t n m) := by
      rw [hleft]
    _ = qPochhammerInfinity b q *
          (qPochhammerInfinity t (q ^ 2) *
            (∑' n : ℕ, ∑' m : ℕ, doubleTerm a b c q t n m)) := by ring
    _ = qPochhammerInfinity b q *
          (qPochhammerInfinity t (q ^ 2) *
            (∑' m : ℕ, ∑' n : ℕ, doubleTerm a b c q t n m)) := by
      rw [hcomm]
    _ = qPochhammerInfinity b q *
          (qPochhammerInfinity (a * t) (q ^ 2) *
            rightSeries a b c q t) := by
      rw [hright]
    _ = qPochhammerInfinity b q *
          qPochhammerInfinity (a * t) (q ^ 2) *
          rightSeries a b c q t := by ring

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

/-- The chapter-wide convention `‖q‖ < 1`. -/
def chapterDomain (q : ℂ) : Prop :=
  ‖q‖ < 1

/-- Every finite prefix of `(a;q)_∞` is nonzero. -/
def DenominatorAdmissible (a q : ℂ) : Prop :=
  ∀ n : ℕ, RNotes.Upstream.finiteQPoch a q n ≠ 0

/--
The left summand of Theorem 1.2.2:
`(a;q²)_n (b;q)_n t^n / ((q²;q²)_n (c;q)_n)`.
-/
noncomputable def leftTerm (a b c q t : ℂ) (n : ℕ) : ℂ :=
  RNotes.Upstream.finiteQPoch a (q ^ 2) n *
      RNotes.Upstream.finiteQPoch b q n /
    (RNotes.Upstream.finiteQPoch (q ^ 2) (q ^ 2) n *
      RNotes.Upstream.finiteQPoch c q n) *
    t ^ n

/-- The series on the left side of Theorem 1.2.2. -/
noncomputable def leftSeries (a b c q t : ℂ) : ℂ :=
  ∑' n : ℕ, leftTerm a b c q t n

/--
The even transformed summand:
`(c/b;q)_{2m} (t;q²)_m b^{2m} /
  ((q;q)_{2m} (a*t;q²)_m)`.
-/
noncomputable def evenTerm (a b c q t : ℂ) (m : ℕ) : ℂ :=
  RNotes.Upstream.finiteQPoch (c / b) q (2 * m) *
      RNotes.Upstream.finiteQPoch t (q ^ 2) m /
    (RNotes.Upstream.finiteQPoch q q (2 * m) *
      RNotes.Upstream.finiteQPoch (a * t) (q ^ 2) m) *
    b ^ (2 * m)

/-- The even transformed series. -/
noncomputable def evenSeries (a b c q t : ℂ) : ℂ :=
  ∑' m : ℕ, evenTerm a b c q t m

/--
The odd transformed summand:
`(c/b;q)_{2m+1} (t*q;q²)_m b^{2m+1} /
  ((q;q)_{2m+1} (a*t*q;q²)_m)`.
-/
noncomputable def oddTerm (a b c q t : ℂ) (m : ℕ) : ℂ :=
  RNotes.Upstream.finiteQPoch (c / b) q (2 * m + 1) *
      RNotes.Upstream.finiteQPoch (t * q) (q ^ 2) m /
    (RNotes.Upstream.finiteQPoch q q (2 * m + 1) *
      RNotes.Upstream.finiteQPoch (a * t * q) (q ^ 2) m) *
    b ^ (2 * m + 1)

/-- The odd transformed series. -/
noncomputable def oddSeries (a b c q t : ℂ) : ℂ :=
  ∑' m : ℕ, oddTerm a b c q t m

/-- The absolutely convergent double-series term in Heine's method. -/
noncomputable def doubleTerm (a b c q t : ℂ) (n m : ℕ) : ℂ :=
  qBinomialTerm a (q ^ 2) t n *
    qBinomialTerm (c / b) q (b * q ^ n) m

/-- Multiplying a power of `q` preserves the open-unit-disk bound on `b`. -/
theorem norm_mul_pow_lt_one (b q : ℂ)
    (hb : ‖b‖ < 1) (hq : chapterDomain q) (n : ℕ) :
    ‖b * q ^ n‖ < 1 := by
  rw [norm_mul, norm_pow]
  have hqpow : ‖q‖ ^ n ≤ 1 :=
    pow_le_one₀ (norm_nonneg q) hq.le
  calc
    ‖b‖ * ‖q‖ ^ n ≤ ‖b‖ * 1 :=
      mul_le_mul_of_nonneg_left hqpow (norm_nonneg b)
    _ = ‖b‖ := by ring
    _ < 1 := hb

/--
The double term is symmetric after interchanging the two indices.  The only
nontrivial algebra is `q^(n*m) = q^(m*n)`.
-/
theorem doubleTerm_rearrange (a b c q t : ℂ) (n m : ℕ) :
    doubleTerm a b c q t n m =
      qBinomialTerm (c / b) q b m *
        qBinomialTerm a (q ^ 2) (t * q ^ m) n := by
  unfold doubleTerm qBinomialTerm
  rw [mul_pow, mul_pow]
  have hpow : (q ^ n) ^ m = (q ^ m) ^ n := by
    rw [← pow_mul, ← pow_mul, Nat.mul_comm n m]
  rw [hpow]
  ring

/--
Uniform coefficient bounds reduce absolute summability of the double series
to two geometric series.  The mixed factor `q^(n*m)` has norm at most one.
-/
theorem doubleTerm_summable (a b c q t : ℂ)
    (hq : chapterDomain q) (hb : ‖b‖ < 1) (ht : ‖t‖ < 1) :
    Summable (Function.uncurry (doubleTerm a b c q t)) := by
  obtain ⟨Ca, hCa⟩ :=
    exists_qBinomialCoefficient_norm_bound
      a (q ^ 2) (Heine.norm_sq_lt_one q hq)
  obtain ⟨Cc, hCc⟩ :=
    exists_qBinomialCoefficient_norm_bound (c / b) q hq
  have hCa0 : 0 ≤ Ca :=
    (norm_nonneg (qBinomialCoefficient a (q ^ 2) 0)).trans (hCa 0)
  have hCc0 : 0 ≤ Cc :=
    (norm_nonneg (qBinomialCoefficient (c / b) q 0)).trans (hCc 0)
  have hgeomT : Summable (fun n : ℕ => Ca * ‖t‖ ^ n) :=
    (summable_geometric_of_lt_one (norm_nonneg t) ht).mul_left Ca
  have hgeomB : Summable (fun m : ℕ => Cc * ‖b‖ ^ m) :=
    (summable_geometric_of_lt_one (norm_nonneg b) hb).mul_left Cc
  have hmajor :
      Summable (fun p : ℕ × ℕ =>
        (Ca * ‖t‖ ^ p.1) * (Cc * ‖b‖ ^ p.2)) :=
    hgeomT.mul_of_nonneg hgeomB
      (fun n => mul_nonneg hCa0 (pow_nonneg (norm_nonneg t) n))
      (fun m => mul_nonneg hCc0 (pow_nonneg (norm_nonneg b) m))
  refine hmajor.of_norm_bounded ?_
  rintro ⟨n, m⟩
  have hqpow : ‖q‖ ^ (n * m) ≤ 1 :=
    pow_le_one₀ (norm_nonneg q) hq.le
  have hleft :
      ‖qBinomialCoefficient a (q ^ 2) n‖ * ‖t‖ ^ n ≤
        Ca * ‖t‖ ^ n :=
    mul_le_mul_of_nonneg_right (hCa n)
      (pow_nonneg (norm_nonneg t) n)
  have hright :
      ‖qBinomialCoefficient (c / b) q m‖ * ‖b‖ ^ m *
          ‖q‖ ^ (n * m) ≤
        Cc * ‖b‖ ^ m := by
    calc
      _ ≤
          (‖qBinomialCoefficient (c / b) q m‖ * ‖b‖ ^ m) * 1 :=
        mul_le_mul_of_nonneg_left hqpow
          (mul_nonneg (norm_nonneg _) (pow_nonneg (norm_nonneg b) m))
      _ = ‖qBinomialCoefficient (c / b) q m‖ * ‖b‖ ^ m := by ring
      _ ≤ Cc * ‖b‖ ^ m :=
        mul_le_mul_of_nonneg_right (hCc m)
          (pow_nonneg (norm_nonneg b) m)
  calc
    ‖Function.uncurry (doubleTerm a b c q t) (n, m)‖ =
        (‖qBinomialCoefficient a (q ^ 2) n‖ * ‖t‖ ^ n) *
          (‖qBinomialCoefficient (c / b) q m‖ * ‖b‖ ^ m *
            ‖q‖ ^ (n * m)) := by
      simp only [Function.uncurry_apply_pair, doubleTerm, qBinomialTerm,
        norm_mul, norm_pow, mul_pow]
      rw [← pow_mul]
      ring
    _ ≤ (Ca * ‖t‖ ^ n) * (Cc * ‖b‖ ^ m) :=
      mul_le_mul hleft hright (by positivity) (by positivity)

/-! ## First q-binomial expansion -/

/--
Multiplying a left summand by `(c;q)_∞` exposes the first q-binomial
series.
-/
theorem leftTerm_product_bridge (a b c q t : ℂ)
    (hq : chapterDomain q) (hb : ‖b‖ < 1) (hb0 : b ≠ 0)
    (hc : DenominatorAdmissible c q) (n : ℕ) :
    qPochhammerInfinity c q * leftTerm a b c q t n =
      qPochhammerInfinity b q *
        (qBinomialTerm a (q ^ 2) t n *
          qBinomialSeries (c / b) q (b * q ^ n)) := by
  have harg := norm_mul_pow_lt_one b q hb hq n
  have hseries :=
    qBinomialTheorem_crossMultiplied
      (c / b) q (b * q ^ n) hq harg
  have hparameter : (c / b) * (b * q ^ n) = c * q ^ n := by
    field_simp [hb0]
  rw [hparameter] at hseries
  have hbSplit :=
    qPochhammerInfinity_eq_finite_mul_shift b q hq n
  have hcSplit :=
    qPochhammerInfinity_eq_finite_mul_shift c q hq n
  rw [hbSplit, hcSplit]
  unfold leftTerm qBinomialTerm qBinomialCoefficient
  have hcFinite := hc n
  have hEuler :=
    finiteEulerPochhammer_ne_zero (q ^ 2)
      (Heine.norm_sq_lt_one q hq) n
  field_simp [hcFinite, hEuler]
  rw [show q ^ n * b = b * q ^ n by ring]
  linear_combination
    -(RNotes.Upstream.finiteQPoch a (q ^ 2) n *
      RNotes.Upstream.finiteQPoch b q n * t ^ n) * hseries

/-- The first expansion identifies the left series with the row-wise sum. -/
theorem left_product_eq_double_sum (a b c q t : ℂ)
    (hq : chapterDomain q) (hb : ‖b‖ < 1) (hb0 : b ≠ 0)
    (hc : DenominatorAdmissible c q) :
    qPochhammerInfinity c q * leftSeries a b c q t =
      qPochhammerInfinity b q *
        ∑' n : ℕ, ∑' m : ℕ, doubleTerm a b c q t n m := by
  calc
    qPochhammerInfinity c q * leftSeries a b c q t =
        ∑' n : ℕ,
          qPochhammerInfinity c q * leftTerm a b c q t n := by
      rw [leftSeries, tsum_mul_left]
    _ = ∑' n : ℕ,
          qPochhammerInfinity b q *
            (∑' m : ℕ, doubleTerm a b c q t n m) := by
      apply tsum_congr
      intro n
      rw [leftTerm_product_bridge a b c q t hq hb hb0 hc n]
      congr 1
      rw [qBinomialSeries, ← tsum_mul_left]
      rfl
    _ = qPochhammerInfinity b q *
          ∑' n : ℕ, ∑' m : ℕ, doubleTerm a b c q t n m := by
      rw [tsum_mul_left]

/-- Absolute summability permits interchange of the two indices. -/
theorem double_sum_comm (a b c q t : ℂ)
    (hq : chapterDomain q) (hb : ‖b‖ < 1) (ht : ‖t‖ < 1) :
    (∑' n : ℕ, ∑' m : ℕ, doubleTerm a b c q t n m) =
      ∑' m : ℕ, ∑' n : ℕ, doubleTerm a b c q t n m := by
  exact (doubleTerm_summable a b c q t hq hb ht).tsum_comm.symm

/-! ## Even and odd column transformations -/

/-- The inner column is the second q-binomial series. -/
theorem column_eq (a b c q t : ℂ) (m : ℕ) :
    (∑' n : ℕ, doubleTerm a b c q t n m) =
      qBinomialTerm (c / b) q b m *
        qBinomialSeries a (q ^ 2) (t * q ^ m) := by
  calc
    (∑' n : ℕ, doubleTerm a b c q t n m) =
        ∑' n : ℕ,
          qBinomialTerm (c / b) q b m *
            qBinomialTerm a (q ^ 2) (t * q ^ m) n := by
      apply tsum_congr
      intro n
      exact doubleTerm_rearrange a b c q t n m
    _ = qBinomialTerm (c / b) q b m *
          qBinomialSeries a (q ^ 2) (t * q ^ m) := by
      rw [qBinomialSeries, tsum_mul_left]

/--
The q-binomial theorem transforms an even column after multiplication by
`(t;q²)_∞`.
-/
theorem even_column_product_bridge (a b c q t : ℂ)
    (hq : chapterDomain q) (ht : ‖t‖ < 1)
    (hat : DenominatorAdmissible (a * t) (q ^ 2)) (m : ℕ) :
    qPochhammerInfinity t (q ^ 2) *
        (∑' n : ℕ, doubleTerm a b c q t n (2 * m)) =
      qPochhammerInfinity (a * t) (q ^ 2) *
        evenTerm a b c q t m := by
  rw [column_eq]
  have hq2 := Heine.norm_sq_lt_one q hq
  have hpow : q ^ (2 * m) = (q ^ 2) ^ m := by
    rw [← pow_mul]
  rw [hpow]
  have harg := Heine.norm_mul_sq_pow_lt_one t q ht hq m
  have hseries :=
    qBinomialTheorem_crossMultiplied
      a (q ^ 2) (t * (q ^ 2) ^ m) hq2 harg
  have hparameter :
      a * (t * (q ^ 2) ^ m) = (a * t) * (q ^ 2) ^ m := by
    ring
  rw [hparameter] at hseries
  have htSplit :=
    qPochhammerInfinity_eq_finite_mul_shift t (q ^ 2) hq2 m
  have hatSplit :=
    qPochhammerInfinity_eq_finite_mul_shift (a * t) (q ^ 2) hq2 m
  rw [htSplit, hatSplit]
  unfold evenTerm qBinomialTerm qBinomialCoefficient
  have hatFinite := hat m
  have hatFinite' :
      RNotes.Upstream.finiteQPoch (t * a) (q ^ 2) m ≠ 0 := by
    simpa [mul_comm] using hatFinite
  have hEuler := finiteEulerPochhammer_ne_zero q hq (2 * m)
  field_simp [hatFinite, hatFinite', hEuler]
  rw [show t * (q ^ 2) ^ m * a = a * t * (q ^ 2) ^ m by ring]
  linear_combination
    (RNotes.Upstream.finiteQPoch (c / b) q (2 * m) *
      RNotes.Upstream.finiteQPoch t (q ^ 2) m * b ^ (2 * m)) *
      hseries

/--
The q-binomial theorem transforms an odd column after multiplication by
`(t*q;q²)_∞`.
-/
theorem odd_column_product_bridge (a b c q t : ℂ)
    (hq : chapterDomain q)
    (htq : ‖t * q‖ < 1)
    (hatq : DenominatorAdmissible (a * t * q) (q ^ 2))
    (m : ℕ) :
    qPochhammerInfinity (t * q) (q ^ 2) *
        (∑' n : ℕ, doubleTerm a b c q t n (2 * m + 1)) =
      qPochhammerInfinity (a * t * q) (q ^ 2) *
        oddTerm a b c q t m := by
  rw [column_eq]
  have hq2 := Heine.norm_sq_lt_one q hq
  have hpow : q ^ (2 * m + 1) = q * (q ^ 2) ^ m := by
    rw [pow_add, ← pow_mul]
    ring
  rw [hpow]
  have harg :=
    Heine.norm_mul_sq_pow_lt_one (t * q) q htq hq m
  have hseries :=
    qBinomialTheorem_crossMultiplied
      a (q ^ 2) ((t * q) * (q ^ 2) ^ m) hq2 harg
  have hparameter :
      a * ((t * q) * (q ^ 2) ^ m) =
        (a * t * q) * (q ^ 2) ^ m := by
    ring
  rw [hparameter] at hseries
  have htSplit :=
    qPochhammerInfinity_eq_finite_mul_shift
      (t * q) (q ^ 2) hq2 m
  have hatSplit :=
    qPochhammerInfinity_eq_finite_mul_shift
      (a * t * q) (q ^ 2) hq2 m
  rw [htSplit, hatSplit]
  unfold oddTerm qBinomialTerm qBinomialCoefficient
  have hatFinite := hatq m
  have hatFinite' :
      RNotes.Upstream.finiteQPoch (t * q * a) (q ^ 2) m ≠ 0 := by
    simpa [mul_assoc, mul_left_comm, mul_comm] using hatFinite
  have hEuler := finiteEulerPochhammer_ne_zero q hq (2 * m + 1)
  field_simp [hatFinite, hatFinite', hEuler]
  have hargument :
      t * q * (q ^ 2) ^ m * a =
        a * t * q * (q ^ 2) ^ m := by
    ring
  rw [hargument]
  linear_combination
    (RNotes.Upstream.finiteQPoch (c / b) q (2 * m + 1) *
      RNotes.Upstream.finiteQPoch (t * q) (q ^ 2) m *
      b ^ (2 * m + 1)) * hseries

/-- The column sums are summable after the Fubini interchange. -/
theorem columns_summable (a b c q t : ℂ)
    (hq : chapterDomain q) (hb : ‖b‖ < 1) (ht : ‖t‖ < 1) :
    Summable (fun m : ℕ =>
      ∑' n : ℕ, doubleTerm a b c q t n m) := by
  have hdouble := doubleTerm_summable a b c q t hq hb ht
  simpa [Function.comp_def] using hdouble.prod_symm.prod

/-- The even subsequence of column sums is summable. -/
theorem even_columns_summable (a b c q t : ℂ)
    (hq : chapterDomain q) (hb : ‖b‖ < 1) (ht : ‖t‖ < 1) :
    Summable (fun m : ℕ =>
      ∑' n : ℕ, doubleTerm a b c q t n (2 * m)) :=
  (columns_summable a b c q t hq hb ht).comp_injective
    (mul_right_injective₀ (by norm_num : (2 : ℕ) ≠ 0))

/-- The odd subsequence of column sums is summable. -/
theorem odd_columns_summable (a b c q t : ℂ)
    (hq : chapterDomain q) (hb : ‖b‖ < 1) (ht : ‖t‖ < 1) :
    Summable (fun m : ℕ =>
      ∑' n : ℕ, doubleTerm a b c q t n (2 * m + 1)) := by
  apply (columns_summable a b c q t hq hb ht).comp_injective
  intro x y hxy
  exact Nat.mul_left_cancel (by norm_num)
    (Nat.add_right_cancel hxy)

/-- Summing the even column bridges gives the even transformed series. -/
theorem even_double_sum_product (a b c q t : ℂ)
    (hq : chapterDomain q) (ht : ‖t‖ < 1)
    (hat : DenominatorAdmissible (a * t) (q ^ 2)) :
    qPochhammerInfinity t (q ^ 2) *
        (∑' m : ℕ, ∑' n : ℕ,
          doubleTerm a b c q t n (2 * m)) =
      qPochhammerInfinity (a * t) (q ^ 2) *
        evenSeries a b c q t := by
  calc
    _ = ∑' m : ℕ,
        qPochhammerInfinity t (q ^ 2) *
          (∑' n : ℕ, doubleTerm a b c q t n (2 * m)) := by
      rw [tsum_mul_left]
    _ = ∑' m : ℕ,
        qPochhammerInfinity (a * t) (q ^ 2) *
          evenTerm a b c q t m := by
      apply tsum_congr
      exact even_column_product_bridge a b c q t hq ht hat
    _ = qPochhammerInfinity (a * t) (q ^ 2) *
        evenSeries a b c q t := by
      rw [evenSeries, tsum_mul_left]

/-- The product argument `t*q` remains inside the open unit disk. -/
theorem norm_tq_lt_one (q t : ℂ)
    (hq : chapterDomain q) (ht : ‖t‖ < 1) :
    ‖t * q‖ < 1 := by
  rw [norm_mul]
  calc
    ‖t‖ * ‖q‖ ≤ ‖t‖ * 1 :=
      mul_le_mul_of_nonneg_left hq.le (norm_nonneg t)
    _ = ‖t‖ := by ring
    _ < 1 := ht

/-- Summing the odd column bridges gives the odd transformed series. -/
theorem odd_double_sum_product (a b c q t : ℂ)
    (hq : chapterDomain q) (ht : ‖t‖ < 1)
    (hatq : DenominatorAdmissible (a * t * q) (q ^ 2)) :
    qPochhammerInfinity (t * q) (q ^ 2) *
        (∑' m : ℕ, ∑' n : ℕ,
          doubleTerm a b c q t n (2 * m + 1)) =
      qPochhammerInfinity (a * t * q) (q ^ 2) *
        oddSeries a b c q t := by
  calc
    _ = ∑' m : ℕ,
        qPochhammerInfinity (t * q) (q ^ 2) *
          (∑' n : ℕ, doubleTerm a b c q t n (2 * m + 1)) := by
      rw [tsum_mul_left]
    _ = ∑' m : ℕ,
        qPochhammerInfinity (a * t * q) (q ^ 2) *
          oddTerm a b c q t m := by
      apply tsum_congr
      exact odd_column_product_bridge a b c q t hq
        (norm_tq_lt_one q t hq ht) hatq
    _ = qPochhammerInfinity (a * t * q) (q ^ 2) *
        oddSeries a b c q t := by
      rw [oddSeries, tsum_mul_left]

/-- A summable sequence is the sum of its even and odd subsequences. -/
theorem columns_eq_even_add_odd (a b c q t : ℂ)
    (hq : chapterDomain q) (hb : ‖b‖ < 1) (ht : ‖t‖ < 1) :
    (∑' m : ℕ, ∑' n : ℕ, doubleTerm a b c q t n m) =
      (∑' m : ℕ, ∑' n : ℕ,
        doubleTerm a b c q t n (2 * m)) +
      (∑' m : ℕ, ∑' n : ℕ,
        doubleTerm a b c q t n (2 * m + 1)) := by
  let f : ℕ → ℂ :=
    fun m => ∑' n : ℕ, doubleTerm a b c q t n m
  have he : Summable (fun m : ℕ => f (2 * m)) := by
    simpa only [f] using
      even_columns_summable a b c q t hq hb ht
  have ho : Summable (fun m : ℕ => f (2 * m + 1)) := by
    simpa only [f] using
      odd_columns_summable a b c q t hq hb ht
  have hsplit := tsum_even_add_odd (f := f) he ho
  simpa only [f] using hsplit.symm

/--
After the Fubini interchange, splitting the columns by parity and applying
the q-binomial theorem produces the two transformed series.
-/
theorem split_double_sum_product (a b c q t : ℂ)
    (hq : chapterDomain q) (hb : ‖b‖ < 1) (ht : ‖t‖ < 1)
    (hat : DenominatorAdmissible (a * t) (q ^ 2))
    (hatq : DenominatorAdmissible (a * t * q) (q ^ 2)) :
    qPochhammerInfinity t (q ^ 2) *
        qPochhammerInfinity (t * q) (q ^ 2) *
        (∑' m : ℕ, ∑' n : ℕ, doubleTerm a b c q t n m) =
      qPochhammerInfinity (a * t) (q ^ 2) *
          qPochhammerInfinity (t * q) (q ^ 2) *
          evenSeries a b c q t +
        qPochhammerInfinity (a * t * q) (q ^ 2) *
          qPochhammerInfinity t (q ^ 2) *
          oddSeries a b c q t := by
  have hsplit := columns_eq_even_add_odd a b c q t hq hb ht
  have hevenBridge :=
    even_double_sum_product a b c q t hq ht hat
  have hoddBridge :=
    odd_double_sum_product a b c q t hq ht hatq
  calc
    qPochhammerInfinity t (q ^ 2) *
          qPochhammerInfinity (t * q) (q ^ 2) *
          (∑' m : ℕ, ∑' n : ℕ, doubleTerm a b c q t n m) =
        qPochhammerInfinity t (q ^ 2) *
          qPochhammerInfinity (t * q) (q ^ 2) *
          ((∑' m : ℕ, ∑' n : ℕ,
              doubleTerm a b c q t n (2 * m)) +
            (∑' m : ℕ, ∑' n : ℕ,
              doubleTerm a b c q t n (2 * m + 1))) := by
        rw [hsplit]
    _ =
        qPochhammerInfinity (t * q) (q ^ 2) *
            (qPochhammerInfinity t (q ^ 2) *
              (∑' m : ℕ, ∑' n : ℕ,
                doubleTerm a b c q t n (2 * m))) +
          qPochhammerInfinity t (q ^ 2) *
            (qPochhammerInfinity (t * q) (q ^ 2) *
              (∑' m : ℕ, ∑' n : ℕ,
                doubleTerm a b c q t n (2 * m + 1))) := by
      ring
    _ =
        qPochhammerInfinity (t * q) (q ^ 2) *
            (qPochhammerInfinity (a * t) (q ^ 2) *
              evenSeries a b c q t) +
          qPochhammerInfinity t (q ^ 2) *
            (qPochhammerInfinity (a * t * q) (q ^ 2) *
              oddSeries a b c q t) := by
      rw [hevenBridge, hoddBridge]
    _ =
        qPochhammerInfinity (a * t) (q ^ 2) *
            qPochhammerInfinity (t * q) (q ^ 2) *
            evenSeries a b c q t +
          qPochhammerInfinity (a * t * q) (q ^ 2) *
            qPochhammerInfinity t (q ^ 2) *
            oddSeries a b c q t := by
      ring

/-! ## Theorem 1.2.2 -/

/--
The denominator-cleared parity-split Heine transformation, Theorem 1.2.2.
All finite denominator conditions occurring in the three displayed series
are explicit.
-/
theorem transformation_crossMultiplied (a b c q t : ℂ)
    (hq : chapterDomain q) (hb : ‖b‖ < 1) (hb0 : b ≠ 0)
    (ht : ‖t‖ < 1)
    (hc : DenominatorAdmissible c q)
    (hat : DenominatorAdmissible (a * t) (q ^ 2))
    (hatq : DenominatorAdmissible (a * t * q) (q ^ 2)) :
    qPochhammerInfinity c q *
        qPochhammerInfinity t (q ^ 2) *
        qPochhammerInfinity (t * q) (q ^ 2) *
        leftSeries a b c q t =
      qPochhammerInfinity b q *
        (qPochhammerInfinity (a * t) (q ^ 2) *
            qPochhammerInfinity (t * q) (q ^ 2) *
            evenSeries a b c q t +
          qPochhammerInfinity (a * t * q) (q ^ 2) *
            qPochhammerInfinity t (q ^ 2) *
            oddSeries a b c q t) := by
  have hleft :=
    left_product_eq_double_sum a b c q t hq hb hb0 hc
  have hcomm := double_sum_comm a b c q t hq hb ht
  have hright :=
    split_double_sum_product a b c q t hq hb ht hat hatq
  calc
    qPochhammerInfinity c q *
          qPochhammerInfinity t (q ^ 2) *
          qPochhammerInfinity (t * q) (q ^ 2) *
          leftSeries a b c q t =
        qPochhammerInfinity t (q ^ 2) *
          qPochhammerInfinity (t * q) (q ^ 2) *
          (qPochhammerInfinity c q * leftSeries a b c q t) := by
      ring
    _ =
        qPochhammerInfinity t (q ^ 2) *
          qPochhammerInfinity (t * q) (q ^ 2) *
          (qPochhammerInfinity b q *
            ∑' n : ℕ, ∑' m : ℕ, doubleTerm a b c q t n m) := by
      rw [hleft]
    _ =
        qPochhammerInfinity b q *
          (qPochhammerInfinity t (q ^ 2) *
            qPochhammerInfinity (t * q) (q ^ 2) *
            (∑' n : ℕ, ∑' m : ℕ,
              doubleTerm a b c q t n m)) := by
      ring
    _ =
        qPochhammerInfinity b q *
          (qPochhammerInfinity t (q ^ 2) *
            qPochhammerInfinity (t * q) (q ^ 2) *
            (∑' m : ℕ, ∑' n : ℕ,
              doubleTerm a b c q t n m)) := by
      rw [hcomm]
    _ =
        qPochhammerInfinity b q *
          (qPochhammerInfinity (a * t) (q ^ 2) *
              qPochhammerInfinity (t * q) (q ^ 2) *
              evenSeries a b c q t +
            qPochhammerInfinity (a * t * q) (q ^ 2) *
              qPochhammerInfinity t (q ^ 2) *
              oddSeries a b c q t) := by
      rw [hright]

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

/-- The chapter-wide convention `‖q‖ < 1`. -/
def chapterDomain (q : ℂ) : Prop :=
  ‖q‖ < 1

/--
The printed local condition: both `a*q` and `k` have positive norm strictly
less than one.
-/
def printedLocalDomain (a k q : ℂ) : Prop :=
  0 < ‖a * q‖ ∧ ‖a * q‖ < 1 ∧ 0 < ‖k‖ ∧ ‖k‖ < 1

/-- The complete norm domain obtained by adjoining the chapter convention. -/
def sourceDomain (a k q : ℂ) : Prop :=
  chapterDomain q ∧ printedLocalDomain a k q

/--
The two non-Euler finite q-Pochhammer denominators in the printed summands
have no zero prefix.
-/
def DenominatorAdmissible (b c q : ℂ) : Prop :=
  Heine.DenominatorAdmissible (c * q) (q ^ 2) ∧
    Heine.DenominatorAdmissible (-b * q) q

/--
The summand multiplied by the infinite-product quotient on the left of
Entry 1.4.1.
-/
noncomputable def leftTerm (a b c k q : ℂ) (n : ℕ) : ℂ :=
  RNotes.Upstream.finiteQPoch (k * q ^ 2) (q ^ 2) n *
      RNotes.Upstream.finiteQPoch (-b * q / a) q n /
    (RNotes.Upstream.finiteQPoch (c * q) (q ^ 2) (n + 1) *
      RNotes.Upstream.finiteQPoch q q n) *
    a ^ n * q ^ n



/-- The summand on the right side of Entry 1.4.1. -/
noncomputable def rightTerm (a b c k q : ℂ) (n : ℕ) : ℂ :=
  RNotes.Upstream.finiteQPoch (c * q / k) (q ^ 2) n *
      RNotes.Upstream.finiteQPoch (a * q) q (2 * n) /
    (RNotes.Upstream.finiteQPoch (q ^ 2) (q ^ 2) n *
      RNotes.Upstream.finiteQPoch (-b * q) q (2 * n + 1)) *
    k ^ n * q ^ (2 * n)







/-! ## Consequences of the printed norm conditions -/

/-- The printed lower bound on `‖a*q‖` forces `a` to be nonzero. -/
theorem a_ne_zero (a k q : ℂ) (hsource : sourceDomain a k q) :
    a ≠ 0 := by
  intro ha
  simp [sourceDomain, printedLocalDomain, ha] at hsource

/-- The printed lower bound on `‖a*q‖` forces `q` to be nonzero. -/
theorem q_ne_zero (a k q : ℂ) (hsource : sourceDomain a k q) :
    q ≠ 0 := by
  intro hq
  simp [sourceDomain, printedLocalDomain, hq] at hsource

/-- The printed lower bound on `‖k‖` forces `k` to be nonzero. -/
theorem k_ne_zero (a k q : ℂ) (hsource : sourceDomain a k q) :
    k ≠ 0 := by
  intro hk
  simp [sourceDomain, printedLocalDomain, hk] at hsource

/-- The substituted Heine variable `k*q²` remains in the open unit disk. -/
theorem norm_k_mul_q_sq_lt_one (a k q : ℂ)
    (hsource : sourceDomain a k q) :
    ‖k * q ^ 2‖ < 1 := by
  rcases hsource with ⟨hq, _haq0, _haq, _hk0, hk⟩
  rw [norm_mul, norm_pow]
  have hq2le : ‖q‖ ^ 2 ≤ 1 :=
    pow_le_one₀ (norm_nonneg q) hq.le
  nlinarith [norm_nonneg k, pow_nonneg (norm_nonneg q) 2]

/-! ## Exact termwise substitution -/

/--
Adding the first factor to a shifted finite q-Pochhammer product gives
`(-b*q;q)_{2n+1}`.
-/
theorem finite_neg_bq_succ_split (b q : ℂ) (n : ℕ) :
    RNotes.Upstream.finiteQPoch (-b * q) q (2 * n + 1) =
      (1 + b * q) *
        RNotes.Upstream.finiteQPoch (-b * q ^ 2) q (2 * n) := by
  rw [show 2 * n + 1 = 1 + 2 * n by omega,
    finiteQPoch_add]
  simp only [RNotes.Upstream.finiteQPoch_succ,
    RNotes.Upstream.finiteQPoch_zero, pow_zero, pow_one, mul_one]
  ring_nf

/--
Adding the first factor to a shifted base-`q²` product gives
`(c*q;q²)_{n+1}`.
-/
theorem finite_cq_succ_split (c q : ℂ) (n : ℕ) :
    RNotes.Upstream.finiteQPoch (c * q) (q ^ 2) (n + 1) =
      (1 - c * q) *
        RNotes.Upstream.finiteQPoch (c * q ^ 3) (q ^ 2) n := by
  rw [show n + 1 = 1 + n by omega, finiteQPoch_add]
  simp only [RNotes.Upstream.finiteQPoch_succ,
    RNotes.Upstream.finiteQPoch_zero, pow_zero, pow_one, mul_one]
  ring_nf

/--
Under the source substitution, the left Heine summand is the source's right
summand multiplied by the missing initial factor `1+b*q`.
-/
theorem heine_leftTerm_eq_factor_rightTerm (a b c k q : ℂ)
    (hsource : sourceDomain a k q)
    (hden : DenominatorAdmissible b c q) (n : ℕ) :
    Heine.leftTerm (c * q / k) (a * q) (-b * q ^ 2) q
        (k * q ^ 2) n =
      (1 + b * q) * rightTerm a b c k q n := by
  have hq := hsource.1
  have hq2 := Heine.norm_sq_lt_one q hq
  have hshift :=
    finiteQPoch_shift_ne_zero (-b * q) q hden.2
  have hshifted :
      RNotes.Upstream.finiteQPoch (-b * q ^ 2) q (2 * n) ≠ 0 := by
    simpa [pow_two, mul_assoc] using hshift (2 * n)
  have hsourceFinite := hden.2 (2 * n + 1)
  have hsourceFinite' :
      RNotes.Upstream.finiteQPoch (-(q * b)) q (2 * n + 1) ≠ 0 := by
    simpa [mul_comm] using hsourceFinite
  have hshifted' :
      RNotes.Upstream.finiteQPoch (-(q ^ 2 * b)) q (2 * n) ≠ 0 := by
    simpa [mul_comm] using hshifted
  have hEuler :=
    finiteEulerPochhammer_ne_zero (q ^ 2) hq2 n
  have hsplit := finite_neg_bq_succ_split b q n
  have hsplit' :
      RNotes.Upstream.finiteQPoch (-(q * b)) q (2 * n + 1) =
        (1 + q * b) *
          RNotes.Upstream.finiteQPoch (-(q ^ 2 * b)) q (2 * n) := by
    simpa [mul_comm] using hsplit
  unfold Heine.leftTerm rightTerm
  field_simp [hshifted, hshifted', hsourceFinite, hsourceFinite', hEuler]
  rw [hsplit']
  rw [mul_pow]
  have hpow : (q ^ 2) ^ n = q ^ (2 * n) := by
    rw [← pow_mul]
  rw [hpow]
  ring

/--
Under the source substitution, the transformed Heine summand is the source's
left summand multiplied by the missing initial factor `1-c*q`.
-/
theorem heine_rightTerm_eq_factor_leftTerm (a b c k q : ℂ)
    (hsource : sourceDomain a k q)
    (hden : DenominatorAdmissible b c q) (n : ℕ) :
    Heine.rightTerm (c * q / k) (a * q) (-b * q ^ 2) q
        (k * q ^ 2) n =
      (1 - c * q) * leftTerm a b c k q n := by
  have hq := hsource.1
  have ha := a_ne_zero a k q hsource
  have hq0 := q_ne_zero a k q hsource
  have hk := k_ne_zero a k q hsource
  have hq2 := Heine.norm_sq_lt_one q hq
  have hshift :=
    finiteQPoch_shift_ne_zero (c * q) (q ^ 2) hden.1
  have hshifted :
      RNotes.Upstream.finiteQPoch (c * q ^ 3) (q ^ 2) n ≠ 0 := by
    simpa [pow_succ, pow_two, mul_assoc] using hshift n
  have hsourceFinite := hden.1 (n + 1)
  have hsourceFinite' :
      RNotes.Upstream.finiteQPoch (q * c) (q ^ 2) (n + 1) ≠ 0 := by
    simpa [mul_comm] using hsourceFinite
  have hshifted' :
      RNotes.Upstream.finiteQPoch (q ^ 3 * c) (q ^ 2) n ≠ 0 := by
    simpa [mul_comm] using hshifted
  have hEuler := finiteEulerPochhammer_ne_zero q hq n
  have hsplit := finite_cq_succ_split c q n
  have hsplit' :
      RNotes.Upstream.finiteQPoch (q * c) (q ^ 2) (n + 1) =
        (1 - q * c) *
          RNotes.Upstream.finiteQPoch (q ^ 3 * c) (q ^ 2) n := by
    simpa [mul_comm] using hsplit
  have hratio :
      (-b * q ^ 2) / (a * q) = -b * q / a := by
    field_simp [ha, hq0]
  have hproduct :
      (c * q / k) * (k * q ^ 2) = c * q ^ 3 := by
    field_simp [hk]
  unfold Heine.rightTerm leftTerm
  rw [hratio, hproduct]
  field_simp [hshifted, hshifted', hsourceFinite, hsourceFinite', hEuler]
  rw [hsplit']
  rw [mul_pow]
  ring





/-- The source denominator assumptions imply `1+b*q ≠ 0`. -/
theorem one_add_bq_ne_zero (b c q : ℂ)
    (hden : DenominatorAdmissible b c q) :
    1 + b * q ≠ 0 := by
  intro hfactor
  apply hden.2 1
  rw [show (1 : ℕ) = 2 * 0 + 1 by norm_num,
    finite_neg_bq_succ_split, hfactor]
  simp

/-- The source denominator assumptions imply `1-c*q ≠ 0`. -/
theorem one_sub_cq_ne_zero (b c q : ℂ)
    (hden : DenominatorAdmissible b c q) :
    1 - c * q ≠ 0 := by
  intro hfactor
  apply hden.1 1
  rw [show (1 : ℕ) = 0 + 1 by norm_num,
    finite_cq_succ_split, hfactor]
  simp





/--
The source denominator assumptions shift to the two denominators required by
the specialized Heine transformation.
-/
theorem heineDenominatorAdmissible (a b c k q : ℂ)
    (hsource : sourceDomain a k q)
    (hden : DenominatorAdmissible b c q) :
    Heine.DenominatorAdmissible (-b * q ^ 2) q ∧
      Heine.DenominatorAdmissible
        ((c * q / k) * (k * q ^ 2)) (q ^ 2) := by
  have hk := k_ne_zero a k q hsource
  constructor
  · first | exact finiteQPoch_shift_ne_zero (-b * q) q hden.2 | (have hsimpa_aux := finiteQPoch_shift_ne_zero (-b * q) q hden.2; simp [pow_two, mul_assoc] at hsimpa_aux; exact hsimpa_aux) | (have hsimpa_aux := finiteQPoch_shift_ne_zero (-b * q) q hden.2; simp [pow_two, mul_assoc] at hsimpa_aux ⊢; exact hsimpa_aux) | simpa [pow_two, mul_assoc] using finiteQPoch_shift_ne_zero (-b * q) q hden.2
  · have hshift :=
      finiteQPoch_shift_ne_zero (c * q) (q ^ 2) hden.1
    have hproduct :
        (c * q / k) * (k * q ^ 2) = (c * q) * (q ^ 2) := by
      field_simp [hk]
    first | exact hshift | (have hsimpa_aux := hshift; simp [hproduct] at hsimpa_aux; exact hsimpa_aux) | (have hsimpa_aux := hshift; simp [hproduct] at hsimpa_aux ⊢; exact hsimpa_aux) | simpa [hproduct] using hshift

/-! ## Analytic convergence of the source series -/

/-- The source's right series is absolutely summable on the explicit domain. -/
theorem rightSeries_summable (a b c k q : ℂ)
    (hsource : sourceDomain a k q)
    (hden : DenominatorAdmissible b c q) :
    Summable (rightTerm a b c k q) := by
  have hHeineDen := heineDenominatorAdmissible a b c k q hsource hden
  have hHeine :=
    Heine.leftSeries_summable
      (c * q / k) (a * q) (-b * q ^ 2) q (k * q ^ 2)
      hsource.1 hsource.2.2.1 (by
        exact mul_ne_zero
          (a_ne_zero a k q hsource) (q_ne_zero a k q hsource))
      (norm_k_mul_q_sq_lt_one a k q hsource) hHeineDen.1
  have hscaled :
      Summable (fun n : ℕ => (1 + b * q) * rightTerm a b c k q n) := by
    apply hHeine.congr
    exact heine_leftTerm_eq_factor_rightTerm a b c k q hsource hden
  exact (summable_mul_left_iff (one_add_bq_ne_zero b c q hden)).mp hscaled

/-- The source's left series is absolutely summable on the explicit domain. -/
theorem leftSeries_summable (a b c k q : ℂ)
    (hsource : sourceDomain a k q)
    (hden : DenominatorAdmissible b c q) :
    Summable (leftTerm a b c k q) := by
  have hHeineDen := heineDenominatorAdmissible a b c k q hsource hden
  have hHeine :=
    Heine.rightSeries_summable
      (c * q / k) (a * q) (-b * q ^ 2) q (k * q ^ 2)
      hsource.1 hsource.2.2.1 (norm_k_mul_q_sq_lt_one a k q hsource)
      hHeineDen.2
  have hscaled :
      Summable (fun n : ℕ => (1 - c * q) * leftTerm a b c k q n) := by
    apply hHeine.congr
    exact heine_rightTerm_eq_factor_leftTerm a b c k q hsource hden
  exact (summable_mul_left_iff (one_sub_cq_ne_zero b c q hden)).mp hscaled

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

/-- The chapter-wide convention `‖q‖ < 1`. -/
def chapterDomain (q : ℂ) : Prop :=
  ‖q‖ < 1

/-- The printed local condition, together with the chapter convention. -/
def sourceDomain (b q : ℂ) : Prop :=
  chapterDomain q ∧ ‖b * q‖ < 1

/--
The two finite q-Pochhammer denominators in the printed summands have no
zero prefix.
-/
def DenominatorAdmissible (a b q : ℂ) : Prop :=
  Heine.DenominatorAdmissible (a * q) (q ^ 2) ∧
    Heine.DenominatorAdmissible (-b * q) q

/-- The summand multiplied by the two products on the left of Entry 1.4.2. -/
noncomputable def leftTerm (a b q : ℂ) (n : ℕ) : ℂ :=
  RNotes.Upstream.finiteQPoch (-q) q n *
      RNotes.Upstream.finiteQPoch (-b * q) q n /
    RNotes.Upstream.finiteQPoch (a * q) (q ^ 2) (n + 1) *
    q ^ n

/-- The series on the left side of Entry 1.4.2. -/
noncomputable def leftSeries (a b q : ℂ) : ℂ :=
  ∑' n : ℕ, leftTerm a b q n

/-- The summand multiplied by `(-b*q;q)_∞` on the right of Entry 1.4.2. -/
noncomputable def rightTerm (a b q : ℂ) (n : ℕ) : ℂ :=
  RNotes.Upstream.finiteQPoch q (q ^ 2) n *
      RNotes.Upstream.finiteQPoch (a * q) (q ^ 2) n /
    RNotes.Upstream.finiteQPoch (-b * q) q (2 * n + 1) *
    q ^ (2 * n)





/-! ## Finite product algebra -/

/--
Splitting the first `2n` Euler factors into odd and even exponents gives
`(q;q)_{2n} = (q;q²)_n (q²;q²)_n`.
-/
theorem finite_euler_even_odd (q : ℂ) (n : ℕ) :
    RNotes.Upstream.finiteQPoch q q (2 * n) =
      RNotes.Upstream.finiteQPoch q (q ^ 2) n *
        RNotes.Upstream.finiteQPoch (q ^ 2) (q ^ 2) n := by
  induction n with
  | zero =>
      simp
  | succ n ih =>
      rw [show 2 * (n + 1) = (2 * n + 1) + 1 by omega,
        RNotes.Upstream.finiteQPoch_succ,
        RNotes.Upstream.finiteQPoch_succ,
        ih,
        RNotes.Upstream.finiteQPoch_succ,
        RNotes.Upstream.finiteQPoch_succ]
      have heven : q ^ (2 * n) = (q ^ 2) ^ n := by
        rw [← pow_mul]
      have hodd : q ^ (2 * n + 1) = q * (q ^ 2) ^ n := by
        rw [pow_add, heven]
        ring
      rw [heven, hodd]
      ring

/--
Multiplying matching factors in `(q;q)_n` and `(-q;q)_n` yields
`(q²;q²)_n`.
-/
theorem finite_euler_mul_neg (q : ℂ) (n : ℕ) :
    RNotes.Upstream.finiteQPoch q q n *
        RNotes.Upstream.finiteQPoch (-q) q n =
      RNotes.Upstream.finiteQPoch (q ^ 2) (q ^ 2) n := by
  induction n with
  | zero =>
      simp
  | succ n ih =>
      rw [RNotes.Upstream.finiteQPoch_succ,
        RNotes.Upstream.finiteQPoch_succ,
        RNotes.Upstream.finiteQPoch_succ,
        ← ih]
      have hpow : (q ^ 2) ^ n = (q ^ n) ^ 2 := by
        rw [← pow_mul, ← pow_mul, Nat.mul_comm]
      rw [hpow]
      ring

/-- The substituted Heine variable `q²` remains in the open unit disk. -/
theorem norm_q_sq_lt_one (q : ℂ) (hq : chapterDomain q) :
    ‖q ^ 2‖ < 1 :=
  Heine.norm_sq_lt_one q hq

/--
The source denominator assumptions shift to the two denominators required by
the specialized Heine transformation.
-/
theorem heineDenominatorAdmissible (a b q : ℂ)
    (hden : DenominatorAdmissible a b q) :
    Heine.DenominatorAdmissible (-b * q ^ 2) q ∧
      Heine.DenominatorAdmissible
        ((a * q) * q ^ 2) (q ^ 2) := by
  constructor
  · first | exact finiteQPoch_shift_ne_zero (-b * q) q hden.2 | (have hsimpa_aux := finiteQPoch_shift_ne_zero (-b * q) q hden.2; simp [pow_two, mul_assoc] at hsimpa_aux; exact hsimpa_aux) | (have hsimpa_aux := finiteQPoch_shift_ne_zero (-b * q) q hden.2; simp [pow_two, mul_assoc] at hsimpa_aux ⊢; exact hsimpa_aux) | simpa [pow_two, mul_assoc] using finiteQPoch_shift_ne_zero (-b * q) q hden.2
  · first | exact finiteQPoch_shift_ne_zero (a * q) (q ^ 2) hden.1 | (have hsimpa_aux := finiteQPoch_shift_ne_zero (a * q) (q ^ 2) hden.1; simp [pow_two, mul_assoc] at hsimpa_aux; exact hsimpa_aux) | (have hsimpa_aux := finiteQPoch_shift_ne_zero (a * q) (q ^ 2) hden.1; simp [pow_two, mul_assoc] at hsimpa_aux ⊢; exact hsimpa_aux) | simpa [pow_two, mul_assoc] using finiteQPoch_shift_ne_zero (a * q) (q ^ 2) hden.1

/-! ## Exact termwise specialization -/

/--
The left Heine summand is `(1+b*q)` times the source's right summand.
-/
theorem heine_leftTerm_eq_factor_rightTerm (a b q : ℂ)
    (hsource : sourceDomain b q)
    (hden : DenominatorAdmissible a b q) (n : ℕ) :
    Heine.leftTerm (a * q) q (-b * q ^ 2) q (q ^ 2) n =
      (1 + b * q) * rightTerm a b q n := by
  by_cases hq0 : q = 0
  · subst q
    by_cases hn : n = 0
    · subst n
      simp [Heine.leftTerm, rightTerm]
    · have h2n : 2 * n ≠ 0 := Nat.mul_ne_zero (by norm_num) hn
      simp [Heine.leftTerm, rightTerm, hn, h2n]
  · have hq := hsource.1
    have hq2 := norm_q_sq_lt_one q hq
    have hshift :=
      finiteQPoch_shift_ne_zero (-b * q) q hden.2
    have hshifted :
        RNotes.Upstream.finiteQPoch (-b * q ^ 2) q (2 * n) ≠ 0 := by
      simpa [pow_two, mul_assoc] using hshift (2 * n)
    have hsourceFinite := hden.2 (2 * n + 1)
    have hsourceFinite' :
        RNotes.Upstream.finiteQPoch (-(q * b)) q (2 * n + 1) ≠ 0 := by
      simpa [mul_comm] using hsourceFinite
    have hshifted' :
        RNotes.Upstream.finiteQPoch (-(q ^ 2 * b)) q (2 * n) ≠ 0 := by
      simpa [mul_comm] using hshifted
    have hEuler :=
      finiteEulerPochhammer_ne_zero (q ^ 2) hq2 n
    have hsplit :=
      Entry_1_4_1.finite_neg_bq_succ_split b q n
    have hsplit' :
        RNotes.Upstream.finiteQPoch (-(q * b)) q (2 * n + 1) =
          (1 + q * b) *
            RNotes.Upstream.finiteQPoch (-(q ^ 2 * b)) q (2 * n) := by
      simpa [mul_comm] using hsplit
    have heven := finite_euler_even_odd q n
    have hpow : (q ^ 2) ^ n = q ^ (2 * n) := by
      rw [← pow_mul]
    unfold Heine.leftTerm rightTerm
    field_simp
      [hshifted, hshifted', hsourceFinite, hsourceFinite', hEuler]
    rw [hsplit', heven, hpow]
    ring

/--
The transformed Heine summand is `(1-a*q)` times the source's left summand.
-/
theorem heine_rightTerm_eq_factor_leftTerm (a b q : ℂ)
    (hsource : sourceDomain b q)
    (hden : DenominatorAdmissible a b q) (n : ℕ) :
    Heine.rightTerm (a * q) q (-b * q ^ 2) q (q ^ 2) n =
      (1 - a * q) * leftTerm a b q n := by
  by_cases hq0 : q = 0
  · subst q
    by_cases hn : n = 0
    · subst n
      simp [Heine.rightTerm, leftTerm]
    · simp [Heine.rightTerm, leftTerm, hn]
  · have hq := hsource.1
    have hq2 := norm_q_sq_lt_one q hq
    have hshift :=
      finiteQPoch_shift_ne_zero (a * q) (q ^ 2) hden.1
    have hshifted :
        RNotes.Upstream.finiteQPoch (a * q ^ 3) (q ^ 2) n ≠ 0 := by
      simpa [pow_succ, pow_two, mul_assoc] using hshift n
    have hsourceFinite := hden.1 (n + 1)
    have hsourceFinite' :
        RNotes.Upstream.finiteQPoch (q * a) (q ^ 2) (n + 1) ≠ 0 := by
      simpa [mul_comm] using hsourceFinite
    have hshifted' :
        RNotes.Upstream.finiteQPoch (q ^ 3 * a) (q ^ 2) n ≠ 0 := by
      simpa [mul_comm] using hshifted
    have hEuler := finiteEulerPochhammer_ne_zero q hq n
    have hsplit :=
      Entry_1_4_1.finite_cq_succ_split a q n
    have hsplit' :
        RNotes.Upstream.finiteQPoch (q * a) (q ^ 2) (n + 1) =
          (1 - q * a) *
            RNotes.Upstream.finiteQPoch (q ^ 3 * a) (q ^ 2) n := by
      simpa [mul_comm] using hsplit
    have hmulneg := finite_euler_mul_neg q n
    have hratio :
        (-b * q ^ 2) / q = -b * q := by
      field_simp [hq0]
    have hproduct :
        (a * q) * q ^ 2 = a * q ^ 3 := by ring
    unfold Heine.rightTerm leftTerm
    rw [hratio, hproduct]
    field_simp
      [hshifted, hshifted', hsourceFinite, hsourceFinite', hEuler]
    rw [hsplit', ← hmulneg]
    ring





/-! ## Boundary case and convergence -/

/-- At zero base, every positive-index left summand vanishes. -/
theorem leftTerm_q_zero_succ (a b : ℂ) (n : ℕ) :
    leftTerm a b 0 (n + 1) = 0 := by
  simp [leftTerm]

/-- At zero base, every positive-index right summand vanishes. -/
theorem rightTerm_q_zero_succ (a b : ℂ) (n : ℕ) :
    rightTerm a b 0 (n + 1) = 0 := by
  have hpos : 2 * (n + 1) ≠ 0 := by omega
  simp [rightTerm, hpos]

/-- The left series has value one at zero base. -/
@[simp] theorem leftSeries_q_zero (a b : ℂ) :
    leftSeries a b 0 = 1 := by
  rw [leftSeries, tsum_eq_single 0]
  · simp [leftTerm]
  · intro n hn
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
    exact leftTerm_q_zero_succ a b n



/-- The source's right series is absolutely summable on the explicit domain. -/
theorem rightSeries_summable (a b q : ℂ)
    (hsource : sourceDomain b q)
    (hden : DenominatorAdmissible a b q) :
    Summable (rightTerm a b q) := by
  by_cases hq0 : q = 0
  · subst q
    apply summable_of_ne_finset_zero (s := {0})
    intro n hn
    have hn0 : n ≠ 0 := by simpa using hn
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn0
    exact rightTerm_q_zero_succ a b n
  · have hHeineDen := heineDenominatorAdmissible a b q hden
    have hHeine :=
      Heine.leftSeries_summable
        (a * q) q (-b * q ^ 2) q (q ^ 2)
        hsource.1 hsource.1 hq0
        (norm_q_sq_lt_one q hsource.1) hHeineDen.1
    have hfactor : 1 + b * q ≠ 0 := by
      intro hzero
      apply hden.2 1
      simp [RNotes.Upstream.finiteQPoch, hzero]
    have hscaled :
        Summable (fun n : ℕ => (1 + b * q) * rightTerm a b q n) := by
      apply hHeine.congr
      exact heine_leftTerm_eq_factor_rightTerm a b q hsource hden
    exact (summable_mul_left_iff hfactor).mp hscaled

/-- The source's left series is absolutely summable on the explicit domain. -/
theorem leftSeries_summable (a b q : ℂ)
    (hsource : sourceDomain b q)
    (hden : DenominatorAdmissible a b q) :
    Summable (leftTerm a b q) := by
  by_cases hq0 : q = 0
  · subst q
    apply summable_of_ne_finset_zero (s := {0})
    intro n hn
    have hn0 : n ≠ 0 := by simpa using hn
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn0
    exact leftTerm_q_zero_succ a b n
  · have hHeineDen := heineDenominatorAdmissible a b q hden
    have hHeine :=
      Heine.rightSeries_summable
        (a * q) q (-b * q ^ 2) q (q ^ 2)
        hsource.1 hsource.1 (norm_q_sq_lt_one q hsource.1)
        hHeineDen.2
    have hfactor : 1 - a * q ≠ 0 := by
      intro hzero
      apply hden.1 1
      simp [RNotes.Upstream.finiteQPoch, hzero]
    have hscaled :
        Summable (fun n : ℕ => (1 - a * q) * leftTerm a b q n) := by
      apply hHeine.congr
      exact heine_rightTerm_eq_factor_leftTerm a b q hsource hden
    exact (summable_mul_left_iff hfactor).mp hscaled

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

/-- The polynomial numerator has the elementary exponential bound
`(‖a‖ + ‖b‖)^n`. -/
theorem norm_scaledFinitePoch_le_general (a b q : ℂ)
    (hq : chapterDomain q) (n : ℕ) :
    ‖scaledFinitePoch a b q n‖ ≤ (‖a‖ + ‖b‖) ^ n := by
  induction n with
  | zero =>
      simp [scaledFinitePoch]
  | succ n ih =>
      have hqpow : ‖q‖ ^ n ≤ 1 :=
        pow_le_one₀ (norm_nonneg q) hq.le
      have hfactor : ‖a + b * q ^ n‖ ≤ ‖a‖ + ‖b‖ := by
        calc
          ‖a + b * q ^ n‖ ≤ ‖a‖ + ‖b * q ^ n‖ := norm_add_le _ _
          _ = ‖a‖ + ‖b‖ * ‖q‖ ^ n := by rw [norm_mul, norm_pow]
          _ ≤ ‖a‖ + ‖b‖ :=
            add_le_add_right
              (mul_le_of_le_one_right (norm_nonneg b) hqpow) _
      rw [scaledFinitePoch_succ, norm_mul, pow_succ]
      exact mul_le_mul ih hfactor (norm_nonneg _)
        (pow_nonneg (by positivity) n)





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

/-- The chapter convention and the two printed local norm conditions. -/
def sourceDomain (a b q : ℂ) : Prop :=
  ‖q‖ < 1 ∧ ‖a * q‖ < 1 ∧ ‖b‖ < 1

/-- The summand on the left side of Entry 1.4.3. -/
noncomputable def leftTerm (a b q : ℂ) (n : ℕ) : ℂ :=
  (a * q) ^ n /
    (RNotes.Upstream.finiteQPoch q q n *
      RNotes.Upstream.finiteQPoch (b * q) (q ^ 2) n)

/-- The series on the left side of Entry 1.4.3. -/
noncomputable def leftSeries (a b q : ℂ) : ℂ :=
  ∑' n : ℕ, leftTerm a b q n

/-- The summand in the numerator series on the right of Entry 1.4.3. -/
noncomputable def rightTerm (a b q : ℂ) (n : ℕ) : ℂ :=
  (-1 : ℂ) ^ n *
      RNotes.Upstream.finiteQPoch (a * q) q (2 * n) *
      b ^ n * q ^ (n ^ 2) /
    RNotes.Upstream.finiteQPoch (q ^ 2) (q ^ 2) n

/-- The numerator series on the right side of Entry 1.4.3. -/
noncomputable def rightSeries (a b q : ℂ) : ℂ :=
  ∑' n : ℕ, rightTerm a b q n

/-- The denominator-cleared form of the source identity. -/
noncomputable def crossMultipliedStatement (a b q : ℂ) : Prop :=
  qPochhammerInfinity (a * q) q *
      qPochhammerInfinity (b * q) (q ^ 2) *
      leftSeries a b q =
    rightSeries a b q



/-! ## Basic analytic consequences -/

/-- The printed bounds imply `‖b*q‖ < 1`. -/
theorem norm_bq_lt_one (a b q : ℂ) (hsource : sourceDomain a b q) :
    ‖b * q‖ < 1 := by
  rw [norm_mul]
  calc
    ‖b‖ * ‖q‖ ≤ ‖b‖ * 1 :=
      mul_le_mul_of_nonneg_left hsource.1.le (norm_nonneg b)
    _ = ‖b‖ := by ring
    _ < 1 := hsource.2.2

/-- Squaring the base preserves its open-unit-disk condition. -/
theorem norm_q_sq_lt_one (a b q : ℂ) (hsource : sourceDomain a b q) :
    ‖q ^ 2‖ < 1 :=
  Heine.norm_sq_lt_one q hsource.1

/-- Every finite `(b*q;q²)_n` denominator is nonzero on the source domain. -/
theorem bq_denominatorAdmissible (a b q : ℂ)
    (hsource : sourceDomain a b q) :
    Heine.DenominatorAdmissible (b * q) (q ^ 2) := by
  intro n
  apply finiteQPoch_ne_zero_of_factors
  intro k
  rw [qPochhammerFactor]
  apply sub_ne_zero.mpr
  intro hfactor
  have hnorm :
      ‖b * q‖ * ‖q ^ 2‖ ^ k = 1 := by
    rw [← norm_pow, ← norm_mul, ← hfactor]
    simp
  have hpow : ‖q ^ 2‖ ^ k ≤ 1 :=
    pow_le_one₀ (norm_nonneg (q ^ 2))
      (norm_q_sq_lt_one a b q hsource).le
  have hlt : ‖b * q‖ * ‖q ^ 2‖ ^ k < 1 := by
    calc
      _ ≤ ‖b * q‖ * 1 :=
        mul_le_mul_of_nonneg_left hpow (norm_nonneg (b * q))
      _ = ‖b * q‖ := by ring
      _ < 1 := norm_bq_lt_one a b q hsource
  exact (ne_of_lt hlt) hnorm

/-! ## The polynomial Heine deformation -/

/--
The singular-looking factor `(b*q/τ;q²)_n τ^n` in polynomial form.
-/
noncomputable def scaledParameterPoch
    (b q τ : ℂ) (n : ℕ) : ℂ :=
  Entry_1_3_2.scaledFinitePoch τ (-b * q) (q ^ 2) n

/-- The series on the left of Heine before `τ → 0`. -/
noncomputable def deformedRightTerm
    (a b q τ : ℂ) (n : ℕ) : ℂ :=
  scaledParameterPoch b q τ n *
      RNotes.Upstream.finiteQPoch (a * q) q (2 * n) /
    RNotes.Upstream.finiteQPoch (q ^ 2) (q ^ 2) n

/-- The corresponding deformed series. -/
noncomputable def deformedRightSeries (a b q τ : ℂ) : ℂ :=
  ∑' n : ℕ, deformedRightTerm a b q τ n

/-- The transformed Heine series before `τ → 0`. -/
noncomputable def deformedLeftTerm
    (a b q τ : ℂ) (n : ℕ) : ℂ :=
  RNotes.Upstream.finiteQPoch τ (q ^ 2) n *
      (a * q) ^ n /
    (RNotes.Upstream.finiteQPoch q q n *
      RNotes.Upstream.finiteQPoch (b * q) (q ^ 2) n)

/-- The corresponding deformed series. -/
noncomputable def deformedLeftSeries (a b q τ : ℂ) : ℂ :=
  ∑' n : ℕ, deformedLeftTerm a b q τ n

/--
Away from `τ = 0`, the scaled polynomial is the finite factor appearing in
the specialized Heine summand.
-/
theorem finitePoch_mul_pow_eq_scaledParameterPoch
    (b q τ : ℂ) (hτ : τ ≠ 0) (n : ℕ) :
    RNotes.Upstream.finiteQPoch (b * q / τ) (q ^ 2) n * τ ^ n =
      scaledParameterPoch b q τ n := by
  have h :=
    Entry_1_3_2.finitePoch_mul_pow_eq_scaledFinitePoch
      τ (-b * q) (q ^ 2) hτ n
  simpa [scaledParameterPoch] using h

/--
At `τ = 0`, the scaled polynomial is
`(-1)^n b^n q^(n^2)`.
-/
theorem scaledParameterPoch_zero (b q : ℂ) (n : ℕ) :
    scaledParameterPoch b q 0 n =
      (-1 : ℂ) ^ n * b ^ n * q ^ (n ^ 2) := by
  induction n with
  | zero =>
      simp [scaledParameterPoch, Entry_1_3_2.scaledFinitePoch]
  | succ n ih =>
      rw [scaledParameterPoch,
        Entry_1_3_2.scaledFinitePoch_succ]
      change
        scaledParameterPoch b q 0 n *
            (0 + -b * q * (q ^ 2) ^ n) =
          (-1 : ℂ) ^ (n + 1) * b ^ (n + 1) * q ^ (n + 1) ^ 2
      rw [ih]
      have hsquare : (n + 1) ^ 2 = n ^ 2 + 2 * n + 1 := by ring
      rw [hsquare, pow_add, pow_add, pow_one]
      simp only [zero_add, pow_one]
      rw [show (q ^ 2) ^ n = q ^ (2 * n) by rw [← pow_mul]]
      ring

/-- The left Heine term is the polynomially deformed right term. -/
theorem heine_leftTerm_eq_deformedRightTerm
    (a b q τ : ℂ) (hτ : τ ≠ 0) (n : ℕ) :
    Heine.leftTerm (b * q / τ) (a * q) 0 q τ n =
      deformedRightTerm a b q τ n := by
  unfold Heine.leftTerm deformedRightTerm
  rw [Entry_1_3_2.finiteQPoch_zero_parameter]
  simp only [mul_one]
  have hscaled :=
    finitePoch_mul_pow_eq_scaledParameterPoch b q τ hτ n
  calc
    RNotes.Upstream.finiteQPoch (b * q / τ) (q ^ 2) n *
          RNotes.Upstream.finiteQPoch (a * q) q (2 * n) /
          RNotes.Upstream.finiteQPoch (q ^ 2) (q ^ 2) n *
          τ ^ n =
        (RNotes.Upstream.finiteQPoch (b * q / τ) (q ^ 2) n *
            τ ^ n) *
          RNotes.Upstream.finiteQPoch (a * q) q (2 * n) /
          RNotes.Upstream.finiteQPoch (q ^ 2) (q ^ 2) n := by ring
    _ = scaledParameterPoch b q τ n *
          RNotes.Upstream.finiteQPoch (a * q) q (2 * n) /
          RNotes.Upstream.finiteQPoch (q ^ 2) (q ^ 2) n := by
      rw [hscaled]

/-- The transformed Heine term is the deformed source-left term. -/
theorem heine_rightTerm_eq_deformedLeftTerm
    (a b q τ : ℂ) (hτ : τ ≠ 0) (n : ℕ) :
    Heine.rightTerm (b * q / τ) (a * q) 0 q τ n =
      deformedLeftTerm a b q τ n := by
  have hproduct : (b * q / τ) * τ = b * q := by
    field_simp [hτ]
  unfold Heine.rightTerm deformedLeftTerm
  rw [hproduct]
  simp [Entry_1_3_2.finiteQPoch_zero_parameter]
  ring

/-- The whole left Heine series is the deformed right series. -/
theorem heine_leftSeries_eq_deformedRightSeries
    (a b q τ : ℂ) (hτ : τ ≠ 0) :
    Heine.leftSeries (b * q / τ) (a * q) 0 q τ =
      deformedRightSeries a b q τ := by
  apply tsum_congr
  exact heine_leftTerm_eq_deformedRightTerm a b q τ hτ

/-- The whole transformed Heine series is the deformed source-left series. -/
theorem heine_rightSeries_eq_deformedLeftSeries
    (a b q τ : ℂ) (hτ : τ ≠ 0) :
    Heine.rightSeries (b * q / τ) (a * q) 0 q τ =
      deformedLeftSeries a b q τ := by
  apply tsum_congr
  exact heine_rightTerm_eq_deformedLeftTerm a b q τ hτ

/-! ## Uniform coefficient bounds -/

/-- A convergent finite q-Pochhammer sequence is uniformly norm-bounded. -/
theorem exists_finiteQPoch_norm_bound (c Q : ℂ) (hQ : ‖Q‖ < 1) :
    ∃ C : ℝ, ∀ n : ℕ,
      ‖RNotes.Upstream.finiteQPoch c Q n‖ ≤ C := by
  obtain ⟨C, hC⟩ :=
    (Metric.isBounded_range_of_tendsto
      (RNotes.Upstream.finiteQPoch c Q)
      (tendsto_finiteQPoch_atTop c Q hQ)).exists_norm_le
  exact ⟨C, fun n => hC _ ⟨n, rfl⟩⟩

/--
If the limiting infinite product is nonzero, the inverses of all finite
q-Pochhammer prefixes are uniformly norm-bounded.
-/
theorem exists_finiteQPoch_inv_norm_bound
    (c Q : ℂ) (hQ : ‖Q‖ < 1)
    (hinf : qPochhammerInfinity c Q ≠ 0) :
    ∃ C : ℝ, ∀ n : ℕ,
      ‖(RNotes.Upstream.finiteQPoch c Q n)⁻¹‖ ≤ C := by
  have ht :
      Tendsto
        (fun n : ℕ => (RNotes.Upstream.finiteQPoch c Q n)⁻¹)
        atTop (𝓝 (qPochhammerInfinity c Q)⁻¹) :=
    (tendsto_finiteQPoch_atTop c Q hQ).inv₀ hinf
  obtain ⟨C, hC⟩ :=
    (Metric.isBounded_range_of_tendsto _ ht).exists_norm_le
  exact ⟨C, fun n => hC _ ⟨n, rfl⟩⟩

/-- The coefficient multiplying the scaled polynomial in the right series. -/
noncomputable def rightCoefficient (a q : ℂ) (n : ℕ) : ℂ :=
  RNotes.Upstream.finiteQPoch (a * q) q (2 * n) /
    RNotes.Upstream.finiteQPoch (q ^ 2) (q ^ 2) n

/-- The inverse finite denominator coefficient in the left series. -/
noncomputable def leftDenominatorCoefficient (b q : ℂ) (n : ℕ) : ℂ :=
  (RNotes.Upstream.finiteQPoch q q n *
    RNotes.Upstream.finiteQPoch (b * q) (q ^ 2) n)⁻¹

/-- The right-series coefficients are uniformly bounded. -/
theorem exists_rightCoefficient_norm_bound
    (a b q : ℂ) (hsource : sourceDomain a b q) :
    ∃ C : ℝ, ∀ n : ℕ, ‖rightCoefficient a q n‖ ≤ C := by
  obtain ⟨C₁, hC₁⟩ :=
    exists_finiteQPoch_norm_bound (a * q) q hsource.1
  have hq2 := norm_q_sq_lt_one a b q hsource
  have hq2inf :
      qPochhammerInfinity (q ^ 2) (q ^ 2) ≠ 0 :=
    qPochhammerInfinity_ne_zero_of_norm_lt_one
      (q ^ 2) (q ^ 2) hq2 hq2
  obtain ⟨C₂, hC₂⟩ :=
    exists_finiteQPoch_inv_norm_bound (q ^ 2) (q ^ 2) hq2 hq2inf
  have hC₁_nonneg : 0 ≤ C₁ :=
    (norm_nonneg
      (RNotes.Upstream.finiteQPoch (a * q) q 0)).trans (hC₁ 0)
  refine ⟨C₁ * C₂, fun n => ?_⟩
  rw [rightCoefficient, div_eq_mul_inv, norm_mul]
  exact mul_le_mul (hC₁ (2 * n)) (hC₂ n)
    (norm_nonneg _) hC₁_nonneg

/-- The left-series inverse denominator coefficients are uniformly bounded. -/
theorem exists_leftDenominatorCoefficient_norm_bound
    (a b q : ℂ) (hsource : sourceDomain a b q) :
    ∃ C : ℝ, ∀ n : ℕ,
      ‖leftDenominatorCoefficient b q n‖ ≤ C := by
  have hq2 := norm_q_sq_lt_one a b q hsource
  have heulerInf := eulerPochhammerInfinity_ne_zero q hsource.1
  have hbqInf :
      qPochhammerInfinity (b * q) (q ^ 2) ≠ 0 :=
    qPochhammerInfinity_ne_zero_of_norm_lt_one
      (b * q) (q ^ 2) (norm_bq_lt_one a b q hsource) hq2
  have ht :
      Tendsto (leftDenominatorCoefficient b q) atTop
        (𝓝
          (qPochhammerInfinity q q *
            qPochhammerInfinity (b * q) (q ^ 2))⁻¹) := by
    apply
      ((tendsto_finiteQPoch_atTop q q hsource.1).mul
        (tendsto_finiteQPoch_atTop (b * q) (q ^ 2) hq2)).inv₀
    exact mul_ne_zero heulerInf hbqInf
  obtain ⟨C, hC⟩ :=
    (Metric.isBounded_range_of_tendsto
      (leftDenominatorCoefficient b q) ht).exists_norm_le
  exact ⟨C, fun n => hC _ ⟨n, rfl⟩⟩

/-! ## A uniformly small nonzero auxiliary parameter -/

/--
A real radius small enough for both geometric majorants used in the Heine
limit.
-/
noncomputable def auxiliaryRadius (a b q : ℂ) : ℝ :=
  (1 - max ‖a * q‖ ‖b * q‖) / 2

/-- The positive real radius, regarded as a complex number. -/
noncomputable def auxiliaryScale (a b q : ℂ) : ℂ :=
  (auxiliaryRadius a b q : ℝ)

/-- The nonzero geometric sequence along which the Heine parameter tends to zero. -/
noncomputable def auxiliaryParameter (a b q : ℂ) (N : ℕ) : ℂ :=
  auxiliaryScale a b q * (q ^ 2) ^ N

/-- The maximum of the two relevant source norms is below one. -/
theorem max_source_norm_lt_one (a b q : ℂ)
    (hsource : sourceDomain a b q) :
    max ‖a * q‖ ‖b * q‖ < 1 :=
  max_lt hsource.2.1 (norm_bq_lt_one a b q hsource)

/-- The auxiliary radius is positive. -/
theorem auxiliaryRadius_pos (a b q : ℂ)
    (hsource : sourceDomain a b q) :
    0 < auxiliaryRadius a b q := by
  rw [auxiliaryRadius]
  linarith [max_source_norm_lt_one a b q hsource]

/-- The auxiliary radius is below one. -/
theorem auxiliaryRadius_lt_one (a b q : ℂ)
    (_hsource : sourceDomain a b q) :
    auxiliaryRadius a b q < 1 := by
  have hmax_nonneg :
      0 ≤ max ‖a * q‖ ‖b * q‖ :=
    le_max_of_le_left (norm_nonneg (a * q))
  rw [auxiliaryRadius]
  linarith

/-- The scaled-polynomial geometric ratio is below one. -/
theorem auxiliaryRadius_add_norm_bq_lt_one (a b q : ℂ)
    (hsource : sourceDomain a b q) :
    auxiliaryRadius a b q + ‖b * q‖ < 1 := by
  have hbq_le :
      ‖b * q‖ ≤ max ‖a * q‖ ‖b * q‖ :=
    le_max_right _ _
  rw [auxiliaryRadius]
  linarith [max_source_norm_lt_one a b q hsource]

/-- The deformed source-left geometric ratio is below one. -/
theorem one_add_auxiliaryRadius_mul_norm_aq_lt_one
    (a b q : ℂ) (hsource : sourceDomain a b q) :
    (1 + auxiliaryRadius a b q) * ‖a * q‖ < 1 := by
  let M : ℝ := max ‖a * q‖ ‖b * q‖
  have hM0 : 0 ≤ M := by
    dsimp [M]
    exact le_max_of_le_left (norm_nonneg (a * q))
  have hM1 : M < 1 := by
    exact max_source_norm_lt_one a b q hsource
  have haq_le : ‖a * q‖ ≤ M := by
    exact le_max_left _ _
  have hrho_nonneg : 0 ≤ auxiliaryRadius a b q :=
    (auxiliaryRadius_pos a b q hsource).le
  have hfactor_nonneg : 0 ≤ 1 + auxiliaryRadius a b q := by positivity
  have hle :
      (1 + auxiliaryRadius a b q) * ‖a * q‖ ≤
        (1 + auxiliaryRadius a b q) * M :=
    mul_le_mul_of_nonneg_left haq_le hfactor_nonneg
  have hpositive : 0 < (1 - M) * (2 - M) :=
    mul_pos (sub_pos.mpr hM1) (by linarith)
  have hrho : auxiliaryRadius a b q = (1 - M) / 2 := by
    rfl
  rw [hrho] at hle ⊢
  nlinarith

/-- The auxiliary complex scale has norm equal to its radius. -/
theorem norm_auxiliaryScale (a b q : ℂ)
    (hsource : sourceDomain a b q) :
    ‖auxiliaryScale a b q‖ = auxiliaryRadius a b q := by
  rw [auxiliaryScale, Complex.norm_real, Real.norm_of_nonneg]
  exact (auxiliaryRadius_pos a b q hsource).le

/-- Every auxiliary parameter has norm at most the chosen radius. -/
theorem norm_auxiliaryParameter_le (a b q : ℂ)
    (hsource : sourceDomain a b q) (N : ℕ) :
    ‖auxiliaryParameter a b q N‖ ≤ auxiliaryRadius a b q := by
  rw [auxiliaryParameter, norm_mul, norm_pow,
    norm_auxiliaryScale a b q hsource]
  have hpow :
      ‖q ^ 2‖ ^ N ≤ 1 :=
    pow_le_one₀ (norm_nonneg (q ^ 2))
      (norm_q_sq_lt_one a b q hsource).le
  simpa using
    mul_le_mul_of_nonneg_left hpow
      (auxiliaryRadius_pos a b q hsource).le

/-- Every auxiliary parameter lies in the open unit disk. -/
theorem norm_auxiliaryParameter_lt_one (a b q : ℂ)
    (hsource : sourceDomain a b q) (N : ℕ) :
    ‖auxiliaryParameter a b q N‖ < 1 :=
  (norm_auxiliaryParameter_le a b q hsource N).trans_lt
    (auxiliaryRadius_lt_one a b q hsource)

/-- If `q` is nonzero, every auxiliary parameter is nonzero. -/
theorem auxiliaryParameter_ne_zero (a b q : ℂ)
    (hsource : sourceDomain a b q) (hq0 : q ≠ 0) (N : ℕ) :
    auxiliaryParameter a b q N ≠ 0 := by
  apply mul_ne_zero
  · rw [auxiliaryScale]
    exact_mod_cast (ne_of_gt (auxiliaryRadius_pos a b q hsource))
  · exact pow_ne_zero N (pow_ne_zero 2 hq0)

/-- The auxiliary parameters tend to zero. -/
theorem tendsto_auxiliaryParameter_zero (a b q : ℂ)
    (hsource : sourceDomain a b q) :
    Tendsto (auxiliaryParameter a b q) atTop (𝓝 0) := by
  have ht :
      Tendsto
        (fun N : ℕ =>
          auxiliaryScale a b q * (q ^ 2) ^ N)
        atTop (𝓝 (auxiliaryScale a b q * 0)) :=
    tendsto_const_nhds.mul
      (tendsto_pow_atTop_nhds_zero_of_norm_lt_one
        (norm_q_sq_lt_one a b q hsource))
  first | exact ht | (have hsimpa_aux := ht; simp [auxiliaryParameter] at hsimpa_aux; exact hsimpa_aux) | (have hsimpa_aux := ht; simp [auxiliaryParameter] at hsimpa_aux ⊢; exact hsimpa_aux) | simpa [auxiliaryParameter] using ht

/-! ## Dominated convergence for the two deformed series -/

/-- The polynomial deformation converges pointwise to its `τ=0` value. -/
theorem tendsto_scaledParameterPoch (a b q : ℂ)
    (hsource : sourceDomain a b q) (n : ℕ) :
    Tendsto
      (fun N : ℕ =>
        scaledParameterPoch b q (auxiliaryParameter a b q N) n)
      atTop (𝓝 (scaledParameterPoch b q 0 n)) := by
  unfold scaledParameterPoch Entry_1_3_2.scaledFinitePoch
  apply tendsto_finset_prod (Finset.range n)
  intro k _hk
  convert
    (tendsto_auxiliaryParameter_zero a b q hsource).add_const
      (-b * q * (q ^ 2) ^ k) using 1 <;> (try rfl)

/-- The finite factor `(τ;q²)_n` converges pointwise to one. -/
theorem tendsto_finite_auxiliaryPoch (a b q : ℂ)
    (hsource : sourceDomain a b q) (n : ℕ) :
    Tendsto
      (fun N : ℕ =>
        RNotes.Upstream.finiteQPoch
          (auxiliaryParameter a b q N) (q ^ 2) n)
      atTop (𝓝 1) := by
  induction n with
  | zero =>
      simp
  | succ n ih =>
      rw [show (1 : ℂ) = 1 * 1 by ring]
      apply ih.mul
      have ht :=
        (tendsto_auxiliaryParameter_zero a b q hsource).mul_const
          ((q ^ 2) ^ n)
      simpa using tendsto_const_nhds.sub ht

/-- The deformed right term is a scaled polynomial times a fixed coefficient. -/
theorem deformedRightTerm_eq
    (a b q τ : ℂ) (n : ℕ) :
    deformedRightTerm a b q τ n =
      scaledParameterPoch b q τ n * rightCoefficient a q n := by
  unfold deformedRightTerm rightCoefficient
  ring

/-- The source right term is the `τ=0` scaled polynomial times that coefficient. -/
theorem rightTerm_eq (a b q : ℂ) (n : ℕ) :
    rightTerm a b q n =
      scaledParameterPoch b q 0 n * rightCoefficient a q n := by
  rw [scaledParameterPoch_zero]
  unfold rightTerm rightCoefficient
  ring

/-- The deformed left term is its finite factor times a fixed coefficient. -/
theorem deformedLeftTerm_eq
    (a b q τ : ℂ) (n : ℕ) :
    deformedLeftTerm a b q τ n =
      RNotes.Upstream.finiteQPoch τ (q ^ 2) n *
        ((a * q) ^ n * leftDenominatorCoefficient b q n) := by
  unfold deformedLeftTerm leftDenominatorCoefficient
  rw [div_eq_mul_inv]
  ring

/-- The source left term is the same fixed coefficient. -/
theorem leftTerm_eq (a b q : ℂ) (n : ℕ) :
    leftTerm a b q n =
      (a * q) ^ n * leftDenominatorCoefficient b q n := by
  unfold leftTerm leftDenominatorCoefficient
  rw [div_eq_mul_inv]

/-- The deformed right terms converge pointwise to the source right terms. -/
theorem tendsto_deformedRightTerm (a b q : ℂ)
    (hsource : sourceDomain a b q) (n : ℕ) :
    Tendsto
      (fun N : ℕ =>
        deformedRightTerm a b q (auxiliaryParameter a b q N) n)
      atTop (𝓝 (rightTerm a b q n)) := by
  rw [rightTerm_eq]
  simpa [deformedRightTerm_eq] using
    (tendsto_scaledParameterPoch a b q hsource n).mul_const
      (rightCoefficient a q n)

/-- The deformed left terms converge pointwise to the source left terms. -/
theorem tendsto_deformedLeftTerm (a b q : ℂ)
    (hsource : sourceDomain a b q) (n : ℕ) :
    Tendsto
      (fun N : ℕ =>
        deformedLeftTerm a b q (auxiliaryParameter a b q N) n)
      atTop (𝓝 (leftTerm a b q n)) := by
  rw [leftTerm_eq]
  simpa [deformedLeftTerm_eq] using
    (tendsto_finite_auxiliaryPoch a b q hsource n).mul_const
      ((a * q) ^ n * leftDenominatorCoefficient b q n)

/-- Uniform geometric bound for the scaled polynomial. -/
theorem norm_scaledParameterPoch_auxiliary_le
    (a b q : ℂ) (hsource : sourceDomain a b q)
    (N n : ℕ) :
    ‖scaledParameterPoch b q (auxiliaryParameter a b q N) n‖ ≤
      (auxiliaryRadius a b q + ‖b * q‖) ^ n := by
  have hbase := norm_q_sq_lt_one a b q hsource
  have hbound :=
    Entry_1_3_2.norm_scaledFinitePoch_le_general
      (auxiliaryParameter a b q N) (-b * q) (q ^ 2) hbase n
  change
    ‖Entry_1_3_2.scaledFinitePoch
        (auxiliaryParameter a b q N) (-b * q) (q ^ 2) n‖ ≤
      (auxiliaryRadius a b q + ‖b * q‖) ^ n
  have hbound' :
      ‖Entry_1_3_2.scaledFinitePoch
          (auxiliaryParameter a b q N) (-b * q) (q ^ 2) n‖ ≤
        (‖auxiliaryParameter a b q N‖ + ‖b * q‖) ^ n := by
    simpa [norm_mul] using hbound
  exact hbound'.trans
    (pow_le_pow_left₀
      (by positivity : 0 ≤ ‖auxiliaryParameter a b q N‖ + ‖b * q‖)
      (by
        linarith [norm_auxiliaryParameter_le a b q hsource N]) n)

/-- Uniform exponential bound for `(τ;q²)_n`. -/
theorem norm_finite_auxiliaryPoch_le
    (a b q : ℂ) (hsource : sourceDomain a b q)
    (N n : ℕ) :
    ‖RNotes.Upstream.finiteQPoch
        (auxiliaryParameter a b q N) (q ^ 2) n‖ ≤
      (1 + auxiliaryRadius a b q) ^ n := by
  have hscaled :=
    Entry_1_3_2.norm_scaledFinitePoch_le_general
      1 (-auxiliaryParameter a b q N) (q ^ 2)
      (norm_q_sq_lt_one a b q hsource) n
  have heq :
      RNotes.Upstream.finiteQPoch
          (auxiliaryParameter a b q N) (q ^ 2) n =
        Entry_1_3_2.scaledFinitePoch
          1 (-auxiliaryParameter a b q N) (q ^ 2) n := by
    simpa using
      Entry_1_3_2.finitePoch_mul_pow_eq_scaledFinitePoch
        1 (-auxiliaryParameter a b q N) (q ^ 2)
        (one_ne_zero : (1 : ℂ) ≠ 0) n
  rw [heq]
  rw [norm_neg, norm_one] at hscaled
  exact hscaled.trans
    (pow_le_pow_left₀
      (by positivity : 0 ≤ 1 + ‖auxiliaryParameter a b q N‖)
      (by
        linarith [norm_auxiliaryParameter_le a b q hsource N]) n)

/-- Tannery's theorem for the polynomially deformed right series. -/
theorem tendsto_deformedRightSeries (a b q : ℂ)
    (hsource : sourceDomain a b q) :
    Tendsto
      (fun N : ℕ =>
        deformedRightSeries a b q (auxiliaryParameter a b q N))
      atTop (𝓝 (rightSeries a b q)) := by
  obtain ⟨C, hC⟩ :=
    exists_rightCoefficient_norm_bound a b q hsource
  let r : ℝ := auxiliaryRadius a b q + ‖b * q‖
  have hr0 : 0 ≤ r := by
    dsimp [r]
    exact add_nonneg (auxiliaryRadius_pos a b q hsource).le
      (norm_nonneg (b * q))
  have hr1 : r < 1 := by
    exact auxiliaryRadius_add_norm_bq_lt_one a b q hsource
  have hbound : Summable (fun n : ℕ => C * r ^ n) :=
    (summable_geometric_of_lt_one hr0 hr1).mul_left C
  have hdominated :
      ∀ᶠ N : ℕ in atTop, ∀ n : ℕ,
        ‖deformedRightTerm a b q
            (auxiliaryParameter a b q N) n‖ ≤
          C * r ^ n := by
    apply Eventually.of_forall
    intro N n
    rw [deformedRightTerm_eq, norm_mul]
    calc
      _ ≤ r ^ n * C :=
        mul_le_mul
          (norm_scaledParameterPoch_auxiliary_le
            a b q hsource N n)
          (hC n) (norm_nonneg _) (pow_nonneg hr0 n)
      _ = C * r ^ n := by ring
  have ht :=
    tendsto_tsum_of_dominated_convergence
      hbound (tendsto_deformedRightTerm a b q hsource) hdominated
  simpa [deformedRightSeries, rightSeries] using ht

/-- Tannery's theorem for the deformed source-left series. -/
theorem tendsto_deformedLeftSeries (a b q : ℂ)
    (hsource : sourceDomain a b q) :
    Tendsto
      (fun N : ℕ =>
        deformedLeftSeries a b q (auxiliaryParameter a b q N))
      atTop (𝓝 (leftSeries a b q)) := by
  obtain ⟨C, hC⟩ :=
    exists_leftDenominatorCoefficient_norm_bound a b q hsource
  let r : ℝ := (1 + auxiliaryRadius a b q) * ‖a * q‖
  have hr0 : 0 ≤ r := by
    dsimp [r]
    exact mul_nonneg
      (add_nonneg zero_le_one (auxiliaryRadius_pos a b q hsource).le)
      (norm_nonneg (a * q))
  have hr1 : r < 1 :=
    one_add_auxiliaryRadius_mul_norm_aq_lt_one a b q hsource
  have hbound : Summable (fun n : ℕ => C * r ^ n) :=
    (summable_geometric_of_lt_one hr0 hr1).mul_left C
  have hdominated :
      ∀ᶠ N : ℕ in atTop, ∀ n : ℕ,
        ‖deformedLeftTerm a b q
            (auxiliaryParameter a b q N) n‖ ≤
          C * r ^ n := by
    apply Eventually.of_forall
    intro N n
    rw [deformedLeftTerm_eq, norm_mul, norm_mul, norm_pow]
    calc
      _ ≤ (1 + auxiliaryRadius a b q) ^ n *
            (‖a * q‖ ^ n * C) :=
        mul_le_mul
          (norm_finite_auxiliaryPoch_le a b q hsource N n)
          (mul_le_mul_of_nonneg_left (hC n)
            (pow_nonneg (norm_nonneg (a * q)) n))
          (mul_nonneg (pow_nonneg (norm_nonneg (a * q)) n)
            (norm_nonneg (leftDenominatorCoefficient b q n)))
          (pow_nonneg
            (add_nonneg zero_le_one
              (auxiliaryRadius_pos a b q hsource).le) n)
      _ = C * r ^ n := by
        dsimp [r]
        rw [mul_pow]
        ring
  have ht :=
    tendsto_tsum_of_dominated_convergence
      hbound (tendsto_deformedLeftTerm a b q hsource) hdominated
  simpa [deformedLeftSeries, leftSeries] using ht

/-! ## Heine specialization and the nondegenerate limit -/

/--
For each nonzero auxiliary parameter, the Heine transformation is exactly
the equality between the two deformed source series.
-/
theorem heine_deformed_identity (a b q : ℂ)
    (hsource : sourceDomain a b q)
    (haq : a * q ≠ 0) (hq0 : q ≠ 0) (N : ℕ) :
    qPochhammerInfinity (auxiliaryParameter a b q N) (q ^ 2) *
        deformedRightSeries a b q (auxiliaryParameter a b q N) =
      qPochhammerInfinity (a * q) q *
        qPochhammerInfinity (b * q) (q ^ 2) *
        deformedLeftSeries a b q (auxiliaryParameter a b q N) := by
  let τ := auxiliaryParameter a b q N
  have hτ : τ ≠ 0 :=
    auxiliaryParameter_ne_zero a b q hsource hq0 N
  have hproduct : (b * q / τ) * τ = b * q := by
    field_simp [hτ]
  have hzeroDen : Heine.DenominatorAdmissible 0 q := by
    intro n
    simp [Entry_1_3_2.finiteQPoch_zero_parameter]
  have htransform :=
    Heine.transformation_crossMultiplied
      (b * q / τ) (a * q) 0 q τ
      hsource.1 hsource.2.1 haq
      (norm_auxiliaryParameter_lt_one a b q hsource N)
      hzeroDen
      (by simpa [hproduct] using bq_denominatorAdmissible a b q hsource)
  rw [hproduct] at htransform
  rw [heine_leftSeries_eq_deformedRightSeries a b q τ hτ,
    heine_rightSeries_eq_deformedLeftSeries a b q τ hτ]
    at htransform
  have hzeroProduct : qPochhammerInfinity 0 q = 1 := by
    simp [qPochhammerInfinity, qPochhammerFactor]
  rw [hzeroProduct, one_mul] at htransform
  simpa [τ, mul_assoc] using htransform

/-- The auxiliary infinite product tends to one. -/
theorem tendsto_auxiliaryProduct_one (a b q : ℂ)
    (hsource : sourceDomain a b q) :
    Tendsto
      (fun N : ℕ =>
        qPochhammerInfinity (auxiliaryParameter a b q N) (q ^ 2))
      atTop (𝓝 1) := by
  simpa [auxiliaryParameter] using
    tendsto_qPochhammerInfinity_parameter_qpow
      (auxiliaryScale a b q) (q ^ 2)
      (norm_q_sq_lt_one a b q hsource)

/--
The denominator-cleared source identity when both internal Heine parameters
`a*q` and `q` are nonzero.
-/
theorem crossMultiplied_of_ne_zero (a b q : ℂ)
    (hsource : sourceDomain a b q)
    (haq : a * q ≠ 0) (hq0 : q ≠ 0) :
    crossMultipliedStatement a b q := by
  have hequality :
      ∀ N : ℕ,
        qPochhammerInfinity (auxiliaryParameter a b q N) (q ^ 2) *
            deformedRightSeries a b q (auxiliaryParameter a b q N) =
          qPochhammerInfinity (a * q) q *
            qPochhammerInfinity (b * q) (q ^ 2) *
            deformedLeftSeries a b q
              (auxiliaryParameter a b q N) :=
    heine_deformed_identity a b q hsource haq hq0
  have hleft :
      Tendsto
        (fun N : ℕ =>
          qPochhammerInfinity (auxiliaryParameter a b q N) (q ^ 2) *
            deformedRightSeries a b q
              (auxiliaryParameter a b q N))
        atTop (𝓝 (rightSeries a b q)) := by
    simpa using
      (tendsto_auxiliaryProduct_one a b q hsource).mul
        (tendsto_deformedRightSeries a b q hsource)
  have hright :
      Tendsto
        (fun N : ℕ =>
          qPochhammerInfinity (a * q) q *
            qPochhammerInfinity (b * q) (q ^ 2) *
            deformedLeftSeries a b q
              (auxiliaryParameter a b q N))
        atTop
        (𝓝
          (qPochhammerInfinity (a * q) q *
            qPochhammerInfinity (b * q) (q ^ 2) *
            leftSeries a b q)) :=
    (tendsto_const_nhds.mul_const
      (qPochhammerInfinity (b * q) (q ^ 2))).mul
        (tendsto_deformedLeftSeries a b q hsource)
  have hlimit :=
    tendsto_nhds_unique
      (hleft.congr' (Eventually.of_forall hequality)) hright
  rw [crossMultipliedStatement]
  exact hlimit.symm

/-! ## Absolute convergence of the source series -/

/-- The source-left series is absolutely summable. -/
theorem leftSeries_summable (a b q : ℂ)
    (hsource : sourceDomain a b q) :
    Summable (leftTerm a b q) := by
  obtain ⟨C, hC⟩ :=
    exists_leftDenominatorCoefficient_norm_bound a b q hsource
  have hbound :
      Summable (fun n : ℕ => C * ‖a * q‖ ^ n) :=
    (summable_geometric_of_lt_one (norm_nonneg (a * q))
      hsource.2.1).mul_left C
  refine hbound.of_norm_bounded ?_
  intro n
  rw [leftTerm_eq, norm_mul, norm_pow]
  calc
    ‖a * q‖ ^ n * ‖leftDenominatorCoefficient b q n‖ ≤
        ‖a * q‖ ^ n * C :=
      mul_le_mul_of_nonneg_left (hC n)
        (pow_nonneg (norm_nonneg (a * q)) n)
    _ = C * ‖a * q‖ ^ n := by ring

/--
The norm of `b^n q^(n²)` is the norm of a quadratic theta-tail term with
parameter `b*q` and base `q²`.
-/
theorem norm_b_pow_mul_q_square (b q : ℂ) (n : ℕ) :
    ‖b ^ n * q ^ (n ^ 2)‖ =
      ‖thetaNatTerm (b * q) (q ^ 2) n‖ := by
  have hchoose : 2 * Nat.choose n 2 + n = n ^ 2 := by
    induction n with
    | zero =>
        simp
    | succ n ih =>
        rw [choose_two_succ]
        calc
          2 * (Nat.choose n 2 + n) + (n + 1) =
              (2 * Nat.choose n 2 + n) + 2 * n + 1 := by ring
          _ = n ^ 2 + 2 * n + 1 := by rw [ih]
          _ = (n + 1) ^ 2 := by ring
  simp only [thetaNatTerm, norm_mul, norm_pow]
  rw [mul_pow]
  rw [show (‖q‖ ^ 2) ^ Nat.choose n 2 =
      ‖q‖ ^ (2 * Nat.choose n 2) by rw [← pow_mul]]
  rw [mul_assoc, ← pow_add, show n + 2 * Nat.choose n 2 =
    2 * Nat.choose n 2 + n by omega, hchoose]

/-- The source-right series is absolutely summable. -/
theorem rightSeries_summable (a b q : ℂ)
    (hsource : sourceDomain a b q) :
    Summable (rightTerm a b q) := by
  obtain ⟨C, hC⟩ :=
    exists_rightCoefficient_norm_bound a b q hsource
  have hbound :
      Summable
        (fun n : ℕ =>
          C * ‖thetaNatTerm (b * q) (q ^ 2) n‖) :=
    (summable_thetaNatTerm (b * q) (q ^ 2)
      (norm_q_sq_lt_one a b q hsource)).norm.mul_left C
  refine hbound.of_norm_bounded ?_
  intro n
  rw [rightTerm_eq, norm_mul, scaledParameterPoch_zero]
  simp only [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
  calc
    ‖b‖ ^ n * ‖q‖ ^ (n ^ 2) * ‖rightCoefficient a q n‖ ≤
        (‖b‖ ^ n * ‖q‖ ^ (n ^ 2)) * C :=
      mul_le_mul_of_nonneg_left (hC n)
        (mul_nonneg (pow_nonneg (norm_nonneg b) n)
          (pow_nonneg (norm_nonneg q) (n ^ 2)))
    _ = C * ‖thetaNatTerm (b * q) (q ^ 2) n‖ := by
      rw [← norm_b_pow_mul_q_square b q n]
      simp only [norm_mul, norm_pow]
      ring

/-! ## The zero-base endpoint -/

/-- Every positive-index left summand vanishes at `q=0`. -/
theorem leftTerm_q_zero_succ (a b : ℂ) (n : ℕ) :
    leftTerm a b 0 (n + 1) = 0 := by
  simp [leftTerm]

/-- Every positive-index right summand vanishes at `q=0`. -/
theorem rightTerm_q_zero_succ (a b : ℂ) (n : ℕ) :
    rightTerm a b 0 (n + 1) = 0 := by
  simp [rightTerm]

/-- The left series has value one at zero base. -/
@[simp] theorem leftSeries_q_zero (a b : ℂ) :
    leftSeries a b 0 = 1 := by
  rw [leftSeries, tsum_eq_single 0]
  · simp [leftTerm]
  · intro n hn
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
    exact leftTerm_q_zero_succ a b n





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

/-- The chapter convention and the two printed local norm conditions. -/
def sourceDomain (a b q : ℂ) : Prop :=
  ‖q‖ < 1 ∧ ‖a‖ < 1 ∧ ‖b‖ < 1

/-- The summand on the left side of Entry 1.4.4. -/
noncomputable def leftTerm (a b q : ℂ) (n : ℕ) : ℂ :=
  (a * q ^ 2) ^ n /
    (RNotes.Upstream.finiteQPoch (q ^ 2) (q ^ 2) n *
      RNotes.Upstream.finiteQPoch (b * q) q (2 * n))

/-- The series on the left side of Entry 1.4.4. -/
noncomputable def leftSeries (a b q : ℂ) : ℂ :=
  ∑' n : ℕ, leftTerm a b q n

/-- The numerator summand on the right side of Entry 1.4.4. -/
noncomputable def rightTerm (a b q : ℂ) (n : ℕ) : ℂ :=
  (-1 : ℂ) ^ n *
      RNotes.Upstream.finiteQPoch (a * q ^ 2) (q ^ 2) n *
      b ^ n * q ^ RNotesQseries.triangular n /
    RNotes.Upstream.finiteQPoch q q n

/-- The numerator series on the right side of Entry 1.4.4. -/
noncomputable def rightSeries (a b q : ℂ) : ℂ :=
  ∑' n : ℕ, rightTerm a b q n





/-! ## Source-domain consequences -/

/-- The product parameter `a*q²` lies in the open unit disk. -/
theorem norm_aq2_lt_one (a b q : ℂ)
    (hsource : sourceDomain a b q) :
    ‖a * q ^ 2‖ < 1 := by
  rw [norm_mul, norm_pow]
  have hq2 : ‖q‖ ^ 2 ≤ 1 :=
    pow_le_one₀ (norm_nonneg q) hsource.1.le
  calc
    ‖a‖ * ‖q‖ ^ 2 ≤ ‖a‖ * 1 :=
      mul_le_mul_of_nonneg_left hq2 (norm_nonneg a)
    _ = ‖a‖ := by ring
    _ < 1 := hsource.2.1

/-- The product parameter `b*q` lies in the open unit disk. -/
theorem norm_bq_lt_one (a b q : ℂ)
    (hsource : sourceDomain a b q) :
    ‖b * q‖ < 1 := by
  rw [norm_mul]
  calc
    ‖b‖ * ‖q‖ ≤ ‖b‖ * 1 :=
      mul_le_mul_of_nonneg_left hsource.1.le (norm_nonneg b)
    _ = ‖b‖ := by ring
    _ < 1 := hsource.2.2

/-- The squared base lies in the open unit disk. -/
theorem norm_q_sq_lt_one (a b q : ℂ)
    (hsource : sourceDomain a b q) :
    ‖q ^ 2‖ < 1 :=
  Heine.norm_sq_lt_one q hsource.1

/-- Every finite `(b*q;q)_{2n}` denominator is nonzero. -/
theorem bq_denominatorAdmissible (a b q : ℂ)
    (hsource : sourceDomain a b q) :
    Heine.DenominatorAdmissible (b * q) q := by
  intro n
  apply finiteQPoch_ne_zero_of_factors
  intro k
  rw [qPochhammerFactor]
  apply sub_ne_zero.mpr
  intro hfactor
  have hnorm : ‖b * q‖ * ‖q‖ ^ k = 1 := by
    rw [← norm_pow, ← norm_mul, ← hfactor]
    simp
  have hpow : ‖q‖ ^ k ≤ 1 :=
    pow_le_one₀ (norm_nonneg q) hsource.1.le
  have hlt : ‖b * q‖ * ‖q‖ ^ k < 1 := by
    calc
      _ ≤ ‖b * q‖ * 1 :=
        mul_le_mul_of_nonneg_left hpow (norm_nonneg (b * q))
      _ = ‖b * q‖ := by ring
      _ < 1 := norm_bq_lt_one a b q hsource
  exact (ne_of_lt hlt) hnorm

/-! ## A uniformly small nonzero `B` parameter -/

/--
Entry 1.4.3's auxiliary radius, specialized so its two controlled norms are
`‖a*q²‖` and `‖b*q‖`.
-/
noncomputable def auxiliaryRadius (a b q : ℂ) : ℝ :=
  Entry_1_4_3.auxiliaryRadius (a * q) b q

/-- The positive real radius as a complex number. -/
noncomputable def auxiliaryScale (a b q : ℂ) : ℂ :=
  (auxiliaryRadius a b q : ℝ)

/-- The nonzero sequence along which the Heine parameter `B` tends to zero. -/
noncomputable def auxiliaryParameter (a b q : ℂ) (N : ℕ) : ℂ :=
  auxiliaryScale a b q * q ^ N

/-- The specialized parameters satisfy Entry 1.4.3's source domain. -/
theorem auxiliarySourceDomain (a b q : ℂ)
    (hsource : sourceDomain a b q) :
    Entry_1_4_3.sourceDomain (a * q) b q := by
  refine ⟨hsource.1, ?_, hsource.2.2⟩
  simpa [mul_assoc, pow_two] using norm_aq2_lt_one a b q hsource

/-- The auxiliary radius is positive. -/
theorem auxiliaryRadius_pos (a b q : ℂ)
    (hsource : sourceDomain a b q) :
    0 < auxiliaryRadius a b q :=
  Entry_1_4_3.auxiliaryRadius_pos
    (a * q) b q (auxiliarySourceDomain a b q hsource)

/-- The auxiliary radius is below one. -/
theorem auxiliaryRadius_lt_one (a b q : ℂ)
    (hsource : sourceDomain a b q) :
    auxiliaryRadius a b q < 1 :=
  Entry_1_4_3.auxiliaryRadius_lt_one
    (a * q) b q (auxiliarySourceDomain a b q hsource)

/-- The scaled-polynomial geometric ratio is below one. -/
theorem auxiliaryRadius_add_norm_bq_lt_one (a b q : ℂ)
    (hsource : sourceDomain a b q) :
    auxiliaryRadius a b q + ‖b * q‖ < 1 :=
  Entry_1_4_3.auxiliaryRadius_add_norm_bq_lt_one
    (a * q) b q (auxiliarySourceDomain a b q hsource)

/--
The geometric ratio controlling the even-index finite product on the source
left is below one.
-/
theorem one_add_auxiliaryRadius_sq_mul_norm_aq2_lt_one
    (a b q : ℂ) (hsource : sourceDomain a b q) :
    (1 + auxiliaryRadius a b q) ^ 2 * ‖a * q ^ 2‖ < 1 := by
  let M : ℝ := max ‖a * q ^ 2‖ ‖b * q‖
  have hM0 : 0 ≤ M := by
    dsimp [M]
    exact le_max_of_le_left (norm_nonneg (a * q ^ 2))
  have hM1 : M < 1 := by
    exact max_lt (norm_aq2_lt_one a b q hsource)
      (norm_bq_lt_one a b q hsource)
  have hx : ‖a * q ^ 2‖ ≤ M := le_max_left _ _
  have hrho :
      auxiliaryRadius a b q = (1 - M) / 2 := by
    unfold auxiliaryRadius Entry_1_4_3.auxiliaryRadius
    congr 2
    simp [M, mul_assoc, pow_two]
  have hfactor :
      0 < (1 - M) ^ 2 * (4 - M) :=
    mul_pos (sq_pos_of_pos (sub_pos.mpr hM1)) (by linarith)
  have hnonneg : 0 ≤ (1 + auxiliaryRadius a b q) ^ 2 := by positivity
  have hle :
      (1 + auxiliaryRadius a b q) ^ 2 * ‖a * q ^ 2‖ ≤
        (1 + auxiliaryRadius a b q) ^ 2 * M :=
    mul_le_mul_of_nonneg_left hx hnonneg
  rw [hrho] at hle ⊢
  nlinarith

/-- The complex auxiliary scale has norm equal to the real radius. -/
theorem norm_auxiliaryScale (a b q : ℂ)
    (hsource : sourceDomain a b q) :
    ‖auxiliaryScale a b q‖ = auxiliaryRadius a b q := by
  rw [auxiliaryScale, Complex.norm_real, Real.norm_of_nonneg]
  exact (auxiliaryRadius_pos a b q hsource).le

/-- Every auxiliary parameter has norm at most the radius. -/
theorem norm_auxiliaryParameter_le (a b q : ℂ)
    (hsource : sourceDomain a b q) (N : ℕ) :
    ‖auxiliaryParameter a b q N‖ ≤ auxiliaryRadius a b q := by
  rw [auxiliaryParameter, norm_mul, norm_pow,
    norm_auxiliaryScale a b q hsource]
  have hpow : ‖q‖ ^ N ≤ 1 :=
    pow_le_one₀ (norm_nonneg q) hsource.1.le
  simpa using mul_le_mul_of_nonneg_left hpow
    (auxiliaryRadius_pos a b q hsource).le

/-- Every auxiliary parameter lies in the open unit disk. -/
theorem norm_auxiliaryParameter_lt_one (a b q : ℂ)
    (hsource : sourceDomain a b q) (N : ℕ) :
    ‖auxiliaryParameter a b q N‖ < 1 :=
  (norm_auxiliaryParameter_le a b q hsource N).trans_lt
    (auxiliaryRadius_lt_one a b q hsource)

/-- If `q` is nonzero, every auxiliary parameter is nonzero. -/
theorem auxiliaryParameter_ne_zero (a b q : ℂ)
    (hsource : sourceDomain a b q) (hq0 : q ≠ 0) (N : ℕ) :
    auxiliaryParameter a b q N ≠ 0 := by
  apply mul_ne_zero
  · rw [auxiliaryScale]
    exact_mod_cast (ne_of_gt (auxiliaryRadius_pos a b q hsource))
  · exact pow_ne_zero N hq0

/-- The auxiliary parameters tend to zero. -/
theorem tendsto_auxiliaryParameter_zero (a b q : ℂ)
    (hsource : sourceDomain a b q) :
    Tendsto (auxiliaryParameter a b q) atTop (𝓝 0) := by
  have ht :
      Tendsto
        (fun N : ℕ => auxiliaryScale a b q * q ^ N)
        atTop (𝓝 (auxiliaryScale a b q * 0)) :=
    tendsto_const_nhds.mul
      (tendsto_pow_atTop_nhds_zero_of_norm_lt_one hsource.1)
  first | exact ht | (have hsimpa_aux := ht; simp [auxiliaryParameter] at hsimpa_aux; exact hsimpa_aux) | (have hsimpa_aux := ht; simp [auxiliaryParameter] at hsimpa_aux ⊢; exact hsimpa_aux) | simpa [auxiliaryParameter] using ht

/-! ## The two deformed series -/

/-- Polynomial form of `(b*q/B;q)_n B^n`. -/
noncomputable def scaledParameterPoch
    (b q B : ℂ) (n : ℕ) : ℂ :=
  Entry_1_3_2.scaledFinitePoch B (-b * q) q n

/-- The source-left series before `B → 0`. -/
noncomputable def deformedLeftTerm
    (a b q B : ℂ) (n : ℕ) : ℂ :=
  RNotes.Upstream.finiteQPoch B q (2 * n) *
      (a * q ^ 2) ^ n /
    (RNotes.Upstream.finiteQPoch (q ^ 2) (q ^ 2) n *
      RNotes.Upstream.finiteQPoch (b * q) q (2 * n))

/-- The corresponding deformed series. -/
noncomputable def deformedLeftSeries (a b q B : ℂ) : ℂ :=
  ∑' n : ℕ, deformedLeftTerm a b q B n

/-- The source-right series before `B → 0`. -/
noncomputable def deformedRightTerm
    (a b q B : ℂ) (n : ℕ) : ℂ :=
  scaledParameterPoch b q B n *
      RNotes.Upstream.finiteQPoch (a * q ^ 2) (q ^ 2) n /
    RNotes.Upstream.finiteQPoch q q n

/-- The corresponding deformed series. -/
noncomputable def deformedRightSeries (a b q B : ℂ) : ℂ :=
  ∑' n : ℕ, deformedRightTerm a b q B n

/-- Away from `B=0`, the polynomial is `(b*q/B;q)_n B^n`. -/
theorem finitePoch_mul_pow_eq_scaledParameterPoch
    (b q B : ℂ) (hB : B ≠ 0) (n : ℕ) :
    RNotes.Upstream.finiteQPoch (b * q / B) q n * B ^ n =
      scaledParameterPoch b q B n := by
  simpa [scaledParameterPoch] using
    Entry_1_3_2.finitePoch_mul_pow_eq_scaledFinitePoch
      B (-b * q) q hB n

/-- The polynomial's value at zero is the source's signed triangular power. -/
theorem scaledParameterPoch_zero (b q : ℂ) (n : ℕ) :
    scaledParameterPoch b q 0 n =
      (-1 : ℂ) ^ n * b ^ n *
        q ^ RNotesQseries.triangular n := by
  induction n with
  | zero =>
      simp [scaledParameterPoch, Entry_1_3_2.scaledFinitePoch]
  | succ n ih =>
      rw [scaledParameterPoch,
        Entry_1_3_2.scaledFinitePoch_succ]
      change
        scaledParameterPoch b q 0 n *
            (0 + -b * q * q ^ n) =
          (-1 : ℂ) ^ (n + 1) * b ^ (n + 1) *
            q ^ RNotesQseries.triangular (n + 1)
      rw [ih, RNotesQseries.triangular_succ, pow_add]
      simp only [zero_add]
      rw [Nat.succ_eq_add_one, pow_add]
      simp only [pow_one]
      ring

/-- The left Heine term is the deformed source-left term. -/
theorem heine_leftTerm_eq_deformedLeftTerm
    (a b q B : ℂ) (n : ℕ) :
    Heine.leftTerm 0 B (b * q) q (a * q ^ 2) n =
      deformedLeftTerm a b q B n := by
  unfold Heine.leftTerm deformedLeftTerm
  simp [Entry_1_3_2.finiteQPoch_zero_parameter]
  ring

/-- The transformed Heine term is the polynomially deformed right term. -/
theorem heine_rightTerm_eq_deformedRightTerm
    (a b q B : ℂ) (hB : B ≠ 0) (n : ℕ) :
    Heine.rightTerm 0 B (b * q) q (a * q ^ 2) n =
      deformedRightTerm a b q B n := by
  unfold Heine.rightTerm deformedRightTerm
  rw [show 0 * (a * q ^ 2) = 0 by ring,
    Entry_1_3_2.finiteQPoch_zero_parameter]
  simp only [mul_one]
  have hscaled :=
    finitePoch_mul_pow_eq_scaledParameterPoch b q B hB n
  calc
    RNotes.Upstream.finiteQPoch (b * q / B) q n *
          RNotes.Upstream.finiteQPoch (a * q ^ 2) (q ^ 2) n /
          RNotes.Upstream.finiteQPoch q q n *
          B ^ n =
        (RNotes.Upstream.finiteQPoch (b * q / B) q n * B ^ n) *
          RNotes.Upstream.finiteQPoch (a * q ^ 2) (q ^ 2) n /
          RNotes.Upstream.finiteQPoch q q n := by ring
    _ = scaledParameterPoch b q B n *
          RNotes.Upstream.finiteQPoch (a * q ^ 2) (q ^ 2) n /
          RNotes.Upstream.finiteQPoch q q n := by rw [hscaled]

/-- Whole-series form of the left termwise specialization. -/
theorem heine_leftSeries_eq_deformedLeftSeries
    (a b q B : ℂ) :
    Heine.leftSeries 0 B (b * q) q (a * q ^ 2) =
      deformedLeftSeries a b q B := by
  apply tsum_congr
  exact heine_leftTerm_eq_deformedLeftTerm a b q B

/-- Whole-series form of the right termwise specialization. -/
theorem heine_rightSeries_eq_deformedRightSeries
    (a b q B : ℂ) (hB : B ≠ 0) :
    Heine.rightSeries 0 B (b * q) q (a * q ^ 2) =
      deformedRightSeries a b q B := by
  apply tsum_congr
  exact heine_rightTerm_eq_deformedRightTerm a b q B hB

/-! ## Coefficient bounds and dominated convergence -/

/-- The fixed inverse denominator coefficient on the source left. -/
noncomputable def leftDenominatorCoefficient (b q : ℂ) (n : ℕ) : ℂ :=
  (RNotes.Upstream.finiteQPoch (q ^ 2) (q ^ 2) n *
    RNotes.Upstream.finiteQPoch (b * q) q (2 * n))⁻¹

/-- The fixed coefficient multiplying the polynomial deformation on the right. -/
noncomputable def rightCoefficient (a q : ℂ) (n : ℕ) : ℂ :=
  RNotes.Upstream.finiteQPoch (a * q ^ 2) (q ^ 2) n /
    RNotes.Upstream.finiteQPoch q q n

/-- The source-left term is a geometric power times its denominator coefficient. -/
theorem leftTerm_eq (a b q : ℂ) (n : ℕ) :
    leftTerm a b q n =
      (a * q ^ 2) ^ n * leftDenominatorCoefficient b q n := by
  unfold leftTerm leftDenominatorCoefficient
  rw [div_eq_mul_inv]

/-- The source-right term is the zero-parameter polynomial times its coefficient. -/
theorem rightTerm_eq (a b q : ℂ) (n : ℕ) :
    rightTerm a b q n =
      scaledParameterPoch b q 0 n * rightCoefficient a q n := by
  rw [scaledParameterPoch_zero]
  unfold rightTerm rightCoefficient
  ring

/-- The deformed left term separates into a varying finite product and a fixed term. -/
theorem deformedLeftTerm_eq (a b q B : ℂ) (n : ℕ) :
    deformedLeftTerm a b q B n =
      RNotes.Upstream.finiteQPoch B q (2 * n) *
        ((a * q ^ 2) ^ n * leftDenominatorCoefficient b q n) := by
  unfold deformedLeftTerm leftDenominatorCoefficient
  rw [div_eq_mul_inv]
  ring

/-- The deformed right term separates into the polynomial and a fixed coefficient. -/
theorem deformedRightTerm_eq (a b q B : ℂ) (n : ℕ) :
    deformedRightTerm a b q B n =
      scaledParameterPoch b q B n * rightCoefficient a q n := by
  unfold deformedRightTerm rightCoefficient
  ring

/-- The source-left denominator coefficients are uniformly bounded. -/
theorem exists_leftDenominatorCoefficient_norm_bound
    (a b q : ℂ) (hsource : sourceDomain a b q) :
    ∃ C : ℝ, ∀ n : ℕ,
      ‖leftDenominatorCoefficient b q n‖ ≤ C := by
  have hq2 := norm_q_sq_lt_one a b q hsource
  have hq2inf :
      qPochhammerInfinity (q ^ 2) (q ^ 2) ≠ 0 :=
    qPochhammerInfinity_ne_zero_of_norm_lt_one
      (q ^ 2) (q ^ 2) hq2 hq2
  have hbqinf :
      qPochhammerInfinity (b * q) q ≠ 0 :=
    qPochhammerInfinity_ne_zero_of_norm_lt_one
      (b * q) q (norm_bq_lt_one a b q hsource) hsource.1
  obtain ⟨C₁, hC₁⟩ :=
    Entry_1_4_3.exists_finiteQPoch_inv_norm_bound
      (q ^ 2) (q ^ 2) hq2 hq2inf
  obtain ⟨C₂, hC₂⟩ :=
    Entry_1_4_3.exists_finiteQPoch_inv_norm_bound
      (b * q) q hsource.1 hbqinf
  have hC₁_nonneg : 0 ≤ C₁ :=
    (norm_nonneg
      (RNotes.Upstream.finiteQPoch (q ^ 2) (q ^ 2) 0)⁻¹).trans
      (hC₁ 0)
  have hC₂_nonneg : 0 ≤ C₂ :=
    (norm_nonneg
      (RNotes.Upstream.finiteQPoch (b * q) q 0)⁻¹).trans
      (hC₂ 0)
  refine ⟨C₁ * C₂, fun n => ?_⟩
  rw [leftDenominatorCoefficient, mul_inv_rev, norm_mul]
  calc
    ‖(RNotes.Upstream.finiteQPoch (b * q) q (2 * n))⁻¹‖ *
          ‖(RNotes.Upstream.finiteQPoch (q ^ 2) (q ^ 2) n)⁻¹‖ ≤
        C₂ * C₁ :=
      mul_le_mul (hC₂ (2 * n)) (hC₁ n)
        (norm_nonneg _) hC₂_nonneg
    _ = C₁ * C₂ := by ring

/-- The source-right coefficients are uniformly bounded. -/
theorem exists_rightCoefficient_norm_bound
    (a b q : ℂ) (hsource : sourceDomain a b q) :
    ∃ C : ℝ, ∀ n : ℕ, ‖rightCoefficient a q n‖ ≤ C := by
  obtain ⟨C₁, hC₁⟩ :=
    Entry_1_4_3.exists_finiteQPoch_norm_bound
      (a * q ^ 2) (q ^ 2) (norm_q_sq_lt_one a b q hsource)
  have heulerInf := eulerPochhammerInfinity_ne_zero q hsource.1
  obtain ⟨C₂, hC₂⟩ :=
    Entry_1_4_3.exists_finiteQPoch_inv_norm_bound
      q q hsource.1 heulerInf
  have hC₁_nonneg : 0 ≤ C₁ :=
    (norm_nonneg
      (RNotes.Upstream.finiteQPoch (a * q ^ 2) (q ^ 2) 0)).trans
      (hC₁ 0)
  refine ⟨C₁ * C₂, fun n => ?_⟩
  rw [rightCoefficient, div_eq_mul_inv, norm_mul]
  exact mul_le_mul (hC₁ n) (hC₂ n)
    (norm_nonneg _) hC₁_nonneg

/-- The varying finite product tends pointwise to one. -/
theorem tendsto_finite_auxiliaryPoch (a b q : ℂ)
    (hsource : sourceDomain a b q) (m : ℕ) :
    Tendsto
      (fun N : ℕ =>
        RNotes.Upstream.finiteQPoch
          (auxiliaryParameter a b q N) q m)
      atTop (𝓝 1) := by
  induction m with
  | zero =>
      simp
  | succ m ih =>
      rw [show (1 : ℂ) = 1 * 1 by ring]
      apply ih.mul
      have ht :=
        (tendsto_auxiliaryParameter_zero a b q hsource).mul_const
          (q ^ m)
      simpa using tendsto_const_nhds.sub ht

/-- The polynomial deformation tends pointwise to its zero value. -/
theorem tendsto_scaledParameterPoch (a b q : ℂ)
    (hsource : sourceDomain a b q) (n : ℕ) :
    Tendsto
      (fun N : ℕ =>
        scaledParameterPoch b q (auxiliaryParameter a b q N) n)
      atTop (𝓝 (scaledParameterPoch b q 0 n)) := by
  unfold scaledParameterPoch Entry_1_3_2.scaledFinitePoch
  apply tendsto_finset_prod (Finset.range n)
  intro k _hk
  convert
    (tendsto_auxiliaryParameter_zero a b q hsource).add_const
      (-b * q * q ^ k) using 1 <;> (try rfl)

/-- The deformed source-left terms converge pointwise. -/
theorem tendsto_deformedLeftTerm (a b q : ℂ)
    (hsource : sourceDomain a b q) (n : ℕ) :
    Tendsto
      (fun N : ℕ =>
        deformedLeftTerm a b q (auxiliaryParameter a b q N) n)
      atTop (𝓝 (leftTerm a b q n)) := by
  rw [leftTerm_eq]
  simpa [deformedLeftTerm_eq] using
    (tendsto_finite_auxiliaryPoch a b q hsource (2 * n)).mul_const
      ((a * q ^ 2) ^ n * leftDenominatorCoefficient b q n)

/-- The deformed source-right terms converge pointwise. -/
theorem tendsto_deformedRightTerm (a b q : ℂ)
    (hsource : sourceDomain a b q) (n : ℕ) :
    Tendsto
      (fun N : ℕ =>
        deformedRightTerm a b q (auxiliaryParameter a b q N) n)
      atTop (𝓝 (rightTerm a b q n)) := by
  rw [rightTerm_eq]
  simpa [deformedRightTerm_eq] using
    (tendsto_scaledParameterPoch a b q hsource n).mul_const
      (rightCoefficient a q n)

/-- Uniform exponential bound for the varying finite product. -/
theorem norm_finite_auxiliaryPoch_le
    (a b q : ℂ) (hsource : sourceDomain a b q)
    (N m : ℕ) :
    ‖RNotes.Upstream.finiteQPoch
        (auxiliaryParameter a b q N) q m‖ ≤
      (1 + auxiliaryRadius a b q) ^ m := by
  have heq :
      RNotes.Upstream.finiteQPoch
          (auxiliaryParameter a b q N) q m =
        Entry_1_3_2.scaledFinitePoch
          1 (-auxiliaryParameter a b q N) q m := by
    simpa using
      Entry_1_3_2.finitePoch_mul_pow_eq_scaledFinitePoch
        1 (-auxiliaryParameter a b q N) q
        (one_ne_zero : (1 : ℂ) ≠ 0) m
  have hbound :=
    Entry_1_3_2.norm_scaledFinitePoch_le_general
      1 (-auxiliaryParameter a b q N) q hsource.1 m
  rw [heq]
  rw [norm_neg, norm_one] at hbound
  exact hbound.trans
    (pow_le_pow_left₀ (by positivity)
      (by linarith [norm_auxiliaryParameter_le a b q hsource N]) m)

/-- Uniform geometric bound for the polynomial deformation. -/
theorem norm_scaledParameterPoch_auxiliary_le
    (a b q : ℂ) (hsource : sourceDomain a b q)
    (N n : ℕ) :
    ‖scaledParameterPoch b q (auxiliaryParameter a b q N) n‖ ≤
      (auxiliaryRadius a b q + ‖b * q‖) ^ n := by
  have hbound :=
    Entry_1_3_2.norm_scaledFinitePoch_le_general
      (auxiliaryParameter a b q N) (-b * q) q hsource.1 n
  change
    ‖Entry_1_3_2.scaledFinitePoch
        (auxiliaryParameter a b q N) (-b * q) q n‖ ≤
      (auxiliaryRadius a b q + ‖b * q‖) ^ n
  have hbound' :
      ‖Entry_1_3_2.scaledFinitePoch
          (auxiliaryParameter a b q N) (-b * q) q n‖ ≤
        (‖auxiliaryParameter a b q N‖ + ‖b * q‖) ^ n := by
    simpa [norm_mul] using hbound
  exact hbound'.trans
    (pow_le_pow_left₀ (by positivity)
      (by linarith [norm_auxiliaryParameter_le a b q hsource N]) n)

/-- Dominated convergence for the deformed source-left series. -/
theorem tendsto_deformedLeftSeries (a b q : ℂ)
    (hsource : sourceDomain a b q) :
    Tendsto
      (fun N : ℕ =>
        deformedLeftSeries a b q (auxiliaryParameter a b q N))
      atTop (𝓝 (leftSeries a b q)) := by
  obtain ⟨C, hC⟩ :=
    exists_leftDenominatorCoefficient_norm_bound a b q hsource
  let r : ℝ :=
    (1 + auxiliaryRadius a b q) ^ 2 * ‖a * q ^ 2‖
  have hr0 : 0 ≤ r := by
    dsimp [r]
    positivity
  have hr1 : r < 1 :=
    one_add_auxiliaryRadius_sq_mul_norm_aq2_lt_one
      a b q hsource
  have hbound : Summable (fun n : ℕ => C * r ^ n) :=
    (summable_geometric_of_lt_one hr0 hr1).mul_left C
  have hdominated :
      ∀ᶠ N : ℕ in atTop, ∀ n : ℕ,
        ‖deformedLeftTerm a b q
            (auxiliaryParameter a b q N) n‖ ≤
          C * r ^ n := by
    apply Eventually.of_forall
    intro N n
    rw [deformedLeftTerm_eq, norm_mul, norm_mul, norm_pow]
    calc
      _ ≤ (1 + auxiliaryRadius a b q) ^ (2 * n) *
            (‖a * q ^ 2‖ ^ n * C) :=
        mul_le_mul
          (norm_finite_auxiliaryPoch_le
            a b q hsource N (2 * n))
          (mul_le_mul_of_nonneg_left (hC n)
            (pow_nonneg (norm_nonneg (a * q ^ 2)) n))
          (mul_nonneg
            (pow_nonneg (norm_nonneg (a * q ^ 2)) n)
            (norm_nonneg (leftDenominatorCoefficient b q n)))
          (pow_nonneg
            (add_nonneg zero_le_one
              (auxiliaryRadius_pos a b q hsource).le) (2 * n))
      _ = C * r ^ n := by
        dsimp [r]
        rw [mul_pow, ← pow_mul]
        ring
  have ht :=
    tendsto_tsum_of_dominated_convergence hbound
      (tendsto_deformedLeftTerm a b q hsource) hdominated
  simpa [deformedLeftSeries, leftSeries] using ht

/-- Dominated convergence for the polynomially deformed right series. -/
theorem tendsto_deformedRightSeries (a b q : ℂ)
    (hsource : sourceDomain a b q) :
    Tendsto
      (fun N : ℕ =>
        deformedRightSeries a b q (auxiliaryParameter a b q N))
      atTop (𝓝 (rightSeries a b q)) := by
  obtain ⟨C, hC⟩ :=
    exists_rightCoefficient_norm_bound a b q hsource
  let r : ℝ := auxiliaryRadius a b q + ‖b * q‖
  have hr0 : 0 ≤ r := by
    dsimp [r]
    exact add_nonneg (auxiliaryRadius_pos a b q hsource).le
      (norm_nonneg (b * q))
  have hr1 : r < 1 :=
    auxiliaryRadius_add_norm_bq_lt_one a b q hsource
  have hbound : Summable (fun n : ℕ => C * r ^ n) :=
    (summable_geometric_of_lt_one hr0 hr1).mul_left C
  have hdominated :
      ∀ᶠ N : ℕ in atTop, ∀ n : ℕ,
        ‖deformedRightTerm a b q
            (auxiliaryParameter a b q N) n‖ ≤
          C * r ^ n := by
    apply Eventually.of_forall
    intro N n
    rw [deformedRightTerm_eq, norm_mul]
    calc
      _ ≤ r ^ n * C :=
        mul_le_mul
          (norm_scaledParameterPoch_auxiliary_le
            a b q hsource N n)
          (hC n) (norm_nonneg _) (pow_nonneg hr0 n)
      _ = C * r ^ n := by ring
  have ht :=
    tendsto_tsum_of_dominated_convergence hbound
      (tendsto_deformedRightTerm a b q hsource) hdominated
  simpa [deformedRightSeries, rightSeries] using ht

/-! ## Heine specialization and passage to the limit -/

/--
For every nonzero auxiliary parameter, the denominator-cleared Heine
transformation is exactly the equality between the two deformed source
series.  This is the finite-parameter identity whose limit is Entry 1.4.4.
-/
theorem heine_deformed_identity (a b q : ℂ)
    (hsource : sourceDomain a b q) (hq0 : q ≠ 0) (N : ℕ) :
    qPochhammerInfinity (b * q) q *
        qPochhammerInfinity (a * q ^ 2) (q ^ 2) *
        deformedLeftSeries a b q (auxiliaryParameter a b q N) =
      qPochhammerInfinity (auxiliaryParameter a b q N) q *
        deformedRightSeries a b q (auxiliaryParameter a b q N) := by
  let B := auxiliaryParameter a b q N
  have hB : B ≠ 0 :=
    auxiliaryParameter_ne_zero a b q hsource hq0 N
  have hzeroDen :
      Heine.DenominatorAdmissible (0 * (a * q ^ 2)) (q ^ 2) := by
    intro n
    simp [Entry_1_3_2.finiteQPoch_zero_parameter]
  have htransform :=
    Heine.transformation_crossMultiplied
      0 B (b * q) q (a * q ^ 2)
      hsource.1
      (norm_auxiliaryParameter_lt_one a b q hsource N)
      hB
      (norm_aq2_lt_one a b q hsource)
      (bq_denominatorAdmissible a b q hsource)
      hzeroDen
  rw [heine_leftSeries_eq_deformedLeftSeries a b q B,
    heine_rightSeries_eq_deformedRightSeries a b q B hB]
    at htransform
  simpa [B, qPochhammerInfinity, qPochhammerFactor,
    mul_assoc] using htransform

/-- The auxiliary infinite product tends to one as `B_N → 0`. -/
theorem tendsto_auxiliaryProduct_one (a b q : ℂ)
    (hsource : sourceDomain a b q) :
    Tendsto
      (fun N : ℕ =>
        qPochhammerInfinity (auxiliaryParameter a b q N) q)
      atTop (𝓝 1) := by
  simpa [auxiliaryParameter] using
    tendsto_qPochhammerInfinity_parameter_qpow
      (auxiliaryScale a b q) q hsource.1



/-! ## Absolute convergence and the zero-base endpoint -/

/-- The source-left series is absolutely summable. -/
theorem leftSeries_summable (a b q : ℂ)
    (hsource : sourceDomain a b q) :
    Summable (leftTerm a b q) := by
  obtain ⟨C, hC⟩ :=
    exists_leftDenominatorCoefficient_norm_bound a b q hsource
  have hbound :
      Summable (fun n : ℕ => C * ‖a * q ^ 2‖ ^ n) :=
    (summable_geometric_of_lt_one (norm_nonneg (a * q ^ 2))
      (norm_aq2_lt_one a b q hsource)).mul_left C
  refine hbound.of_norm_bounded ?_
  intro n
  rw [leftTerm_eq, norm_mul, norm_pow]
  calc
    ‖a * q ^ 2‖ ^ n * ‖leftDenominatorCoefficient b q n‖ ≤
        ‖a * q ^ 2‖ ^ n * C :=
      mul_le_mul_of_nonneg_left (hC n)
        (pow_nonneg (norm_nonneg (a * q ^ 2)) n)
    _ = C * ‖a * q ^ 2‖ ^ n := by ring

/-- The zero-parameter polynomial has norm at most `‖b‖^n`. -/
theorem norm_scaledParameterPoch_zero_le
    (b q : ℂ) (hq : ‖q‖ < 1) (n : ℕ) :
    ‖scaledParameterPoch b q 0 n‖ ≤ ‖b‖ ^ n := by
  rw [scaledParameterPoch_zero, norm_mul, norm_mul, norm_pow,
    norm_pow, norm_neg, norm_one, one_pow, one_mul]
  have hqpow :
      ‖q‖ ^ RNotesQseries.triangular n ≤ 1 :=
    pow_le_one₀ (norm_nonneg q) hq.le
  simpa using
    mul_le_mul_of_nonneg_left hqpow
      (pow_nonneg (norm_nonneg b) n)

/-- The source-right series is absolutely summable. -/
theorem rightSeries_summable (a b q : ℂ)
    (hsource : sourceDomain a b q) :
    Summable (rightTerm a b q) := by
  obtain ⟨C, hC⟩ :=
    exists_rightCoefficient_norm_bound a b q hsource
  have hbound :
      Summable (fun n : ℕ => C * ‖b‖ ^ n) :=
    (summable_geometric_of_lt_one (norm_nonneg b)
      hsource.2.2).mul_left C
  refine hbound.of_norm_bounded ?_
  intro n
  rw [rightTerm_eq, norm_mul]
  calc
    ‖scaledParameterPoch b q 0 n‖ * ‖rightCoefficient a q n‖ ≤
        ‖b‖ ^ n * C :=
      mul_le_mul
        (norm_scaledParameterPoch_zero_le b q hsource.1 n)
        (hC n) (norm_nonneg _)
        (pow_nonneg (norm_nonneg b) n)
    _ = C * ‖b‖ ^ n := by ring

/-- Every positive-index left summand vanishes at `q=0`. -/
theorem leftTerm_q_zero_succ (a b : ℂ) (n : ℕ) :
    leftTerm a b 0 (n + 1) = 0 := by
  simp [leftTerm]

/-- Every positive-index right summand vanishes at `q=0`. -/
theorem rightTerm_q_zero_succ (a b : ℂ) (n : ℕ) :
    rightTerm a b 0 (n + 1) = 0 := by
  have htri :
      RNotesQseries.triangular (n + 1) ≠ 0 := by
    rw [RNotesQseries.triangular_succ]
    omega
  simp [rightTerm, htri]

/-- The left series has value one at zero base. -/
@[simp] theorem leftSeries_q_zero (a b : ℂ) :
    leftSeries a b 0 = 1 := by
  rw [leftSeries, tsum_eq_single 0]
  · simp [leftTerm]
  · intro n hn
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
    exact leftTerm_q_zero_succ a b n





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





/-- Elementary exponential bound for `(z*c;Q)_n` on a closed disk. -/
theorem norm_finiteQPoch_parameter_le (c Q z : ℂ) (R : ℝ)
    (hQ : ‖Q‖ < 1) (_hR : 0 ≤ R) (hz : ‖z‖ ≤ R) (n : ℕ) :
    ‖RNotes.Upstream.finiteQPoch (z * c) Q n‖ ≤
      (1 + R * ‖c‖) ^ n := by
  have heq :
      RNotes.Upstream.finiteQPoch (z * c) Q n =
        Entry_1_3_2.scaledFinitePoch 1 (-(z * c)) Q n := by
    simpa using
      Entry_1_3_2.finitePoch_mul_pow_eq_scaledFinitePoch
        1 (-(z * c)) Q (one_ne_zero : (1 : ℂ) ≠ 0) n
  have hbound :=
    Entry_1_3_2.norm_scaledFinitePoch_le_general
      1 (-(z * c)) Q hQ n
  rw [heq]
  rw [norm_neg, norm_mul, norm_one] at hbound
  have hzc : ‖z‖ * ‖c‖ ≤ R * ‖c‖ :=
    mul_le_mul_of_nonneg_right hz (norm_nonneg c)
  exact hbound.trans
    (pow_le_pow_left₀ (by positivity) (add_le_add_right hzc 1) n)



/-! ## A reusable entire finite-Pochhammer series

Many notebook entries contain a series whose `n`th coefficient is a fixed
rapidly decaying weight multiplied by `(z*c;Q)_n`.  The next construction
isolates the common analytic argument: finite q-Pochhammers grow at most
exponentially on compact `z`-disks, while the supplied weight absorbs every
exponential and the extra linear factor arising after differentiation.
-/

















/-- An exponential factor times a triangular q-tail is summable. -/
theorem summable_pow_mul_triangular
    (K : ℝ) (q : ℂ) (hK : 0 ≤ K) (hq : ‖q‖ < 1) :
    Summable (fun n : ℕ =>
      K ^ n * ‖q ^ RNotesQseries.triangular n‖) := by
  let c : ℂ := ((K : ℝ) : ℂ) * q
  have ht := (summable_thetaNatTerm c q hq).norm
  have hc : ‖c‖ = K * ‖q‖ := by
    dsimp [c]
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hK]
  apply ht.congr
  intro n
  rw [thetaNatTerm, norm_mul, norm_pow, hc, norm_pow,
    RNotesQseries.triangular,
    RNotes.forward_triangular_eq_choose_add, pow_add, norm_mul, norm_pow,
    mul_pow]
  simp only [norm_pow]
  ring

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



/-- The summand on the left side of Entry 1.4.6. -/
noncomputable def leftTerm (a q : ℂ) (n : ℕ) : ℂ :=
  RNotes.Upstream.finiteQPoch (a * q) q n * q ^ (n ^ 2) /
    RNotes.Upstream.finiteQPoch (q ^ 2) (q ^ 2) n

/-- The series on the left side of Entry 1.4.6. -/
noncomputable def leftSeries (a q : ℂ) : ℂ :=
  ∑' n : ℕ, leftTerm a q n











/-! ## Automatic denominator admissibility -/

/--
A q-Pochhammer parameter strictly inside the unit disk has no zero finite
prefix when its base is also inside the unit disk.
-/
theorem denominatorAdmissible_of_norm_lt_one (c Q : ℂ)
    (hc : ‖c‖ < 1) (hQ : ‖Q‖ < 1) :
    ParityHeine.DenominatorAdmissible c Q := by
  intro n
  apply finiteQPoch_ne_zero_of_factors
  intro k
  rw [qPochhammerFactor]
  apply sub_ne_zero.mpr
  intro hfactor
  have hnorm : ‖c‖ * ‖Q‖ ^ k = 1 := by
    rw [← norm_pow, ← norm_mul, ← hfactor]
    simp
  have hpow : ‖Q‖ ^ k ≤ 1 :=
    pow_le_one₀ (norm_nonneg Q) hQ.le
  have hlt : ‖c‖ * ‖Q‖ ^ k < 1 := by
    calc
      _ ≤ ‖c‖ * 1 :=
        mul_le_mul_of_nonneg_left hpow (norm_nonneg c)
      _ = ‖c‖ := by ring
      _ < 1 := hc
  exact (ne_of_lt hlt) hnorm



/-! ## The limiting parity transformation -/

/-- The series before its even/odd decomposition. -/
noncomputable def parityLeftTerm (b q : ℂ) (n : ℕ) : ℂ :=
  RNotes.Upstream.finiteQPoch b q n * q ^ (n ^ 2) /
    RNotes.Upstream.finiteQPoch (q ^ 2) (q ^ 2) n

/-- The series before its even/odd decomposition. -/
noncomputable def parityLeftSeries (b q : ℂ) : ℂ :=
  ∑' n : ℕ, parityLeftTerm b q n









/-- Maximum of the two geometric ratios controlled by the deformation. -/
noncomputable def auxiliaryMaximum (b q : ℂ) : ℝ :=
  max ‖q‖ (‖b‖ ^ 2)

/-- A positive radius small enough for all three dominated-convergence bounds. -/
noncomputable def auxiliaryRadius (b q : ℂ) : ℝ :=
  (1 - auxiliaryMaximum b q) / 2

/-- The auxiliary radius regarded as a complex number. -/
noncomputable def auxiliaryScale (b q : ℂ) : ℂ :=
  (auxiliaryRadius b q : ℝ)

/-- A nonzero geometric sequence tending to zero. -/
noncomputable def auxiliaryParameter (b q : ℂ) (N : ℕ) : ℂ :=
  auxiliaryScale b q * (q ^ 2) ^ N

/-- The singular finite product in polynomial form. -/
noncomputable def scaledSquarePoch (q τ : ℂ) (n : ℕ) : ℂ :=
  Entry_1_3_2.scaledFinitePoch τ q (q ^ 2) n

/-- The deformed left summand before `τ → 0`. -/
noncomputable def deformedLeftTerm (b q τ : ℂ) (n : ℕ) : ℂ :=
  scaledSquarePoch q τ n *
      RNotes.Upstream.finiteQPoch b q n /
    RNotes.Upstream.finiteQPoch (q ^ 2) (q ^ 2) n

/-- The deformed left series. -/
noncomputable def deformedLeftSeries (b q τ : ℂ) : ℂ :=
  ∑' n : ℕ, deformedLeftTerm b q τ n









/-- The maximum controlling the auxiliary radius is below one. -/
theorem auxiliaryMaximum_lt_one (b q : ℂ)
    (hq : sourceDomain q) (hb : ‖b‖ < 1) :
    auxiliaryMaximum b q < 1 := by
  rw [auxiliaryMaximum]
  exact max_lt hq (pow_lt_one₀ (norm_nonneg b) hb (by norm_num))

/-- The auxiliary radius is positive. -/
theorem auxiliaryRadius_pos (b q : ℂ)
    (hq : sourceDomain q) (hb : ‖b‖ < 1) :
    0 < auxiliaryRadius b q := by
  rw [auxiliaryRadius]
  linarith [auxiliaryMaximum_lt_one b q hq hb]

/-- The auxiliary radius is less than one. -/
theorem auxiliaryRadius_lt_one (b q : ℂ)
    (_hq : sourceDomain q) (_hb : ‖b‖ < 1) :
    auxiliaryRadius b q < 1 := by
  have hM0 : 0 ≤ auxiliaryMaximum b q := by
    rw [auxiliaryMaximum]
    exact le_max_of_le_left (norm_nonneg q)
  rw [auxiliaryRadius]
  linarith

/-- The scaled-polynomial ratio is below one. -/
theorem auxiliaryRadius_add_norm_q_lt_one (b q : ℂ)
    (hq : sourceDomain q) (hb : ‖b‖ < 1) :
    auxiliaryRadius b q + ‖q‖ < 1 := by
  have hqM : ‖q‖ ≤ auxiliaryMaximum b q := by
    rw [auxiliaryMaximum]
    exact le_max_left _ _
  rw [auxiliaryRadius]
  linarith [auxiliaryMaximum_lt_one b q hq hb]



/-- The norm of the auxiliary complex scale is its real radius. -/
theorem norm_auxiliaryScale (b q : ℂ)
    (hq : sourceDomain q) (hb : ‖b‖ < 1) :
    ‖auxiliaryScale b q‖ = auxiliaryRadius b q := by
  rw [auxiliaryScale, Complex.norm_real, Real.norm_of_nonneg]
  exact (auxiliaryRadius_pos b q hq hb).le

/-- Every auxiliary parameter has norm at most the radius. -/
theorem norm_auxiliaryParameter_le (b q : ℂ)
    (hq : sourceDomain q) (hb : ‖b‖ < 1) (N : ℕ) :
    ‖auxiliaryParameter b q N‖ ≤ auxiliaryRadius b q := by
  rw [auxiliaryParameter, norm_mul, norm_pow,
    norm_auxiliaryScale b q hq hb]
  have hq2 := Heine.norm_sq_lt_one q hq
  have hpow : ‖q ^ 2‖ ^ N ≤ 1 :=
    pow_le_one₀ (norm_nonneg (q ^ 2)) hq2.le
  simpa using mul_le_mul_of_nonneg_left hpow
    (auxiliaryRadius_pos b q hq hb).le

/-- Every auxiliary parameter lies in the open unit disk. -/
theorem norm_auxiliaryParameter_lt_one (b q : ℂ)
    (hq : sourceDomain q) (hb : ‖b‖ < 1) (N : ℕ) :
    ‖auxiliaryParameter b q N‖ < 1 :=
  (norm_auxiliaryParameter_le b q hq hb N).trans_lt
    (auxiliaryRadius_lt_one b q hq hb)

/-- The auxiliary parameters are nonzero when `q` is nonzero. -/
theorem auxiliaryParameter_ne_zero (b q : ℂ)
    (hq : sourceDomain q) (hb : ‖b‖ < 1)
    (hq0 : q ≠ 0) (N : ℕ) :
    auxiliaryParameter b q N ≠ 0 := by
  apply mul_ne_zero
  · rw [auxiliaryScale]
    exact_mod_cast ne_of_gt (auxiliaryRadius_pos b q hq hb)
  · exact pow_ne_zero N (pow_ne_zero 2 hq0)

/-- The auxiliary parameters tend to zero. -/
theorem tendsto_auxiliaryParameter_zero (b q : ℂ)
    (hq : sourceDomain q) :
    Tendsto (auxiliaryParameter b q) atTop (𝓝 0) := by
  have ht :
      Tendsto
        (fun N : ℕ => auxiliaryScale b q * (q ^ 2) ^ N)
        atTop (𝓝 (auxiliaryScale b q * 0)) :=
    tendsto_const_nhds.mul
      (tendsto_pow_atTop_nhds_zero_of_norm_lt_one
        (Heine.norm_sq_lt_one q hq))
  first | exact ht | (have hsimpa_aux := ht; simp [auxiliaryParameter] at hsimpa_aux; exact hsimpa_aux) | (have hsimpa_aux := ht; simp [auxiliaryParameter] at hsimpa_aux ⊢; exact hsimpa_aux) | simpa [auxiliaryParameter] using ht



/-- At `τ=0`, the scaled product is `q^(n²)`. -/
theorem scaledSquarePoch_zero (q : ℂ) (n : ℕ) :
    scaledSquarePoch q 0 n = q ^ (n ^ 2) := by
  induction n with
  | zero =>
      simp [scaledSquarePoch, Entry_1_3_2.scaledFinitePoch]
  | succ n ih =>
      rw [scaledSquarePoch,
        Entry_1_3_2.scaledFinitePoch_succ]
      rw [zero_add, ← scaledSquarePoch]
      rw [ih]
      have hsquare : (n + 1) ^ 2 = n ^ 2 + 2 * n + 1 := by
        ring
      rw [hsquare, pow_add, pow_add, pow_one, ← pow_mul]
      ring













/-! ## Dominated convergence in the singular limit -/

/-- Fixed coefficient in the deformed left summand. -/
noncomputable def leftCoefficient (b q : ℂ) (n : ℕ) : ℂ :=
  RNotes.Upstream.finiteQPoch b q n *
    (RNotes.Upstream.finiteQPoch (q ^ 2) (q ^ 2) n)⁻¹





/-- The deformed left term is a varying polynomial times a fixed coefficient. -/
theorem deformedLeftTerm_eq (b q τ : ℂ) (n : ℕ) :
    deformedLeftTerm b q τ n =
      scaledSquarePoch q τ n * leftCoefficient b q n := by
  unfold deformedLeftTerm leftCoefficient
  rw [div_eq_mul_inv]
  ring





/-- The limiting left term has the same fixed coefficient. -/
theorem parityLeftTerm_eq (b q : ℂ) (n : ℕ) :
    parityLeftTerm b q n =
      q ^ (n ^ 2) * leftCoefficient b q n := by
  unfold parityLeftTerm leftCoefficient
  rw [div_eq_mul_inv]
  ring





/-- The polynomial deformation converges pointwise. -/
theorem tendsto_scaledSquarePoch (b q : ℂ)
    (hq : sourceDomain q) (n : ℕ) :
    Tendsto
      (fun N : ℕ =>
        scaledSquarePoch q (auxiliaryParameter b q N) n)
      atTop (𝓝 (q ^ (n ^ 2))) := by
  rw [← scaledSquarePoch_zero q n]
  unfold scaledSquarePoch Entry_1_3_2.scaledFinitePoch
  apply tendsto_finset_prod (Finset.range n)
  intro k _hk
  convert
    (tendsto_auxiliaryParameter_zero b q hq).add_const
      (q * (q ^ 2) ^ k) using 1 <;> (try rfl)

/-- A finite q-Pochhammer whose parameter tends to zero tends to one. -/
theorem tendsto_finite_auxiliaryPoch (b q d : ℂ)
    (hq : sourceDomain q) (n : ℕ) :
    Tendsto
      (fun N : ℕ =>
        RNotes.Upstream.finiteQPoch
          (auxiliaryParameter b q N * d) (q ^ 2) n)
      atTop (𝓝 1) := by
  induction n with
  | zero =>
      simp
  | succ n ih =>
      rw [show (1 : ℂ) = 1 * 1 by ring]
      apply ih.mul
      have ht :=
        (tendsto_auxiliaryParameter_zero b q hq).mul_const
          (d * (q ^ 2) ^ n)
      simpa [mul_assoc] using tendsto_const_nhds.sub ht

/-- Pointwise convergence of the deformed left term. -/
theorem tendsto_deformedLeftTerm (b q : ℂ)
    (hq : sourceDomain q) (n : ℕ) :
    Tendsto
      (fun N : ℕ =>
        deformedLeftTerm b q (auxiliaryParameter b q N) n)
      atTop (𝓝 (parityLeftTerm b q n)) := by
  rw [parityLeftTerm_eq]
  simpa [deformedLeftTerm_eq] using
    (tendsto_scaledSquarePoch b q hq n).mul_const
      (leftCoefficient b q n)





/-- Uniform bound for the polynomial deformation. -/
theorem norm_scaledSquarePoch_auxiliary_le (b q : ℂ)
    (hq : sourceDomain q) (hb : ‖b‖ < 1)
    (N n : ℕ) :
    ‖scaledSquarePoch q (auxiliaryParameter b q N) n‖ ≤
      (auxiliaryRadius b q + ‖q‖) ^ n := by
  have hbound :=
    Entry_1_3_2.norm_scaledFinitePoch_le_general
      (auxiliaryParameter b q N) q (q ^ 2)
      (Heine.norm_sq_lt_one q hq) n
  change
    ‖Entry_1_3_2.scaledFinitePoch
        (auxiliaryParameter b q N) q (q ^ 2) n‖ ≤
      (auxiliaryRadius b q + ‖q‖) ^ n
  exact hbound.trans
    (pow_le_pow_left₀ (by positivity)
      (add_le_add
        (norm_auxiliaryParameter_le b q hq hb N) le_rfl) n)

/-- Uniform exponential bound for a varying finite q-Pochhammer. -/
theorem norm_finite_auxiliaryPoch_le (b q d : ℂ)
    (hq : sourceDomain q) (hb : ‖b‖ < 1)
    (hd : ‖d‖ ≤ 1) (N m : ℕ) :
    ‖RNotes.Upstream.finiteQPoch
        (auxiliaryParameter b q N * d) (q ^ 2) m‖ ≤
      (1 + auxiliaryRadius b q) ^ m := by
  have heq :
      RNotes.Upstream.finiteQPoch
          (auxiliaryParameter b q N * d) (q ^ 2) m =
        Entry_1_3_2.scaledFinitePoch
          1 (-(auxiliaryParameter b q N * d)) (q ^ 2) m := by
    simpa using
      Entry_1_3_2.finitePoch_mul_pow_eq_scaledFinitePoch
        1 (-(auxiliaryParameter b q N * d)) (q ^ 2)
        (one_ne_zero : (1 : ℂ) ≠ 0) m
  have hbound :=
    Entry_1_3_2.norm_scaledFinitePoch_le_general
      1 (-(auxiliaryParameter b q N * d)) (q ^ 2)
      (Heine.norm_sq_lt_one q hq) m
  rw [heq]
  rw [norm_neg, norm_one, norm_mul] at hbound
  have hparameter :
      ‖auxiliaryParameter b q N‖ * ‖d‖ ≤
        auxiliaryRadius b q := by
    calc
      _ ≤ ‖auxiliaryParameter b q N‖ * 1 :=
        mul_le_mul_of_nonneg_left hd (norm_nonneg _)
      _ = ‖auxiliaryParameter b q N‖ := by ring
      _ ≤ auxiliaryRadius b q :=
        norm_auxiliaryParameter_le b q hq hb N
  exact hbound.trans
    (pow_le_pow_left₀ (by positivity)
      (add_le_add le_rfl hparameter) m)

/-- The fixed left coefficients are uniformly bounded. -/
theorem exists_leftCoefficient_norm_bound (b q : ℂ)
    (hq : sourceDomain q) :
    ∃ C : ℝ, ∀ n : ℕ, ‖leftCoefficient b q n‖ ≤ C := by
  obtain ⟨C₁, hC₁⟩ :=
    Entry_1_4_3.exists_finiteQPoch_norm_bound b q hq
  have hq2 := Heine.norm_sq_lt_one q hq
  have hinf :
      qPochhammerInfinity (q ^ 2) (q ^ 2) ≠ 0 :=
    qPochhammerInfinity_ne_zero_of_norm_lt_one
      (q ^ 2) (q ^ 2) hq2 hq2
  obtain ⟨C₂, hC₂⟩ :=
    Entry_1_4_3.exists_finiteQPoch_inv_norm_bound
      (q ^ 2) (q ^ 2) hq2 hinf
  have hC₁0 : 0 ≤ C₁ :=
    (norm_nonneg (RNotes.Upstream.finiteQPoch b q 0)).trans (hC₁ 0)
  have hC₂0 : 0 ≤ C₂ :=
    (norm_nonneg
      (RNotes.Upstream.finiteQPoch (q ^ 2) (q ^ 2) 0)⁻¹).trans
      (hC₂ 0)
  refine ⟨C₁ * C₂, ?_⟩
  intro n
  rw [leftCoefficient, norm_mul]
  exact mul_le_mul (hC₁ n) (hC₂ n) (norm_nonneg _) hC₁0





/-- Dominated convergence for the deformed left series. -/
theorem tendsto_deformedLeftSeries (b q : ℂ)
    (hq : sourceDomain q) (hb : ‖b‖ < 1) :
    Tendsto
      (fun N : ℕ =>
        deformedLeftSeries b q (auxiliaryParameter b q N))
      atTop (𝓝 (parityLeftSeries b q)) := by
  obtain ⟨C, hC⟩ := exists_leftCoefficient_norm_bound b q hq
  let r : ℝ := auxiliaryRadius b q + ‖q‖
  have hr0 : 0 ≤ r := by
    dsimp [r]
    exact add_nonneg (auxiliaryRadius_pos b q hq hb).le (norm_nonneg q)
  have hr1 : r < 1 :=
    auxiliaryRadius_add_norm_q_lt_one b q hq hb
  have hbound : Summable (fun n : ℕ => C * r ^ n) :=
    (summable_geometric_of_lt_one hr0 hr1).mul_left C
  have hdominated :
      ∀ᶠ N : ℕ in atTop, ∀ n : ℕ,
        ‖deformedLeftTerm b q
            (auxiliaryParameter b q N) n‖ ≤ C * r ^ n := by
    apply Eventually.of_forall
    intro N n
    rw [deformedLeftTerm_eq, norm_mul]
    calc
      _ ≤ r ^ n * C :=
        mul_le_mul
          (norm_scaledSquarePoch_auxiliary_le b q hq hb N n)
          (hC n) (norm_nonneg _) (pow_nonneg hr0 n)
      _ = C * r ^ n := by ring
  have ht :=
    tendsto_tsum_of_dominated_convergence hbound
      (tendsto_deformedLeftTerm b q hq) hdominated
  simpa [deformedLeftSeries, parityLeftSeries] using ht





/-! ## Specialization of Theorem 1.2.2 and passage to the limit -/







/-- The first varying infinite product tends to one. -/
theorem tendsto_auxiliaryProduct_one (b q : ℂ)
    (hq : sourceDomain q) :
    Tendsto
      (fun N : ℕ =>
        qPochhammerInfinity
          (auxiliaryParameter b q N) (q ^ 2))
      atTop (𝓝 1) := by
  have hq2 := Heine.norm_sq_lt_one q hq
  simpa [auxiliaryParameter] using
    tendsto_qPochhammerInfinity_parameter_qpow
      (auxiliaryScale b q) (q ^ 2) hq2





/-! ## Equation (1.4.2) on the local convergence disk -/







/-! ## The even Heine branch: equation (1.4.3) -/















































































/-! ## The odd Heine branch: equation (1.4.4) -/

/-- A finite q-Pochhammer splits into its even and odd indexed factors. -/
theorem finitePoch_even_odd (c Q : ℂ) (n : ℕ) :
    RNotes.Upstream.finiteQPoch c Q (2 * n) =
      RNotes.Upstream.finiteQPoch c (Q ^ 2) n *
        RNotes.Upstream.finiteQPoch (c * Q) (Q ^ 2) n := by
  induction n with
  | zero =>
      simp
  | succ n ih =>
      rw [show 2 * (n + 1) = (2 * n + 1) + 1 by omega,
        RNotes.Upstream.finiteQPoch_succ,
        RNotes.Upstream.finiteQPoch_succ, ih,
        RNotes.Upstream.finiteQPoch_succ,
        RNotes.Upstream.finiteQPoch_succ]
      have heven : Q ^ (2 * n) = (Q ^ 2) ^ n := by
        rw [← pow_mul]
      have hodd : Q ^ (2 * n + 1) = Q * (Q ^ 2) ^ n := by
        rw [pow_add, heven]
        ring
      rw [heven, hodd]
      ring





































































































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





/-- The forward triangular exponent is at most the square exponent. -/
theorem triangular_le_sq (n : ℕ) :
    RNotesQseries.triangular n ≤ n ^ 2 := by
  have ht := RNotesQseries.two_mul_triangular n
  nlinarith

/-- The quadratic q-tail is bounded by the forward triangular tail. -/
theorem norm_sqPower_le_triangularPower (q : ℂ)
    (hq : sourceDomain q) (n : ℕ) :
    ‖q ^ (n ^ 2)‖ ≤
      ‖q ^ RNotesQseries.triangular n‖ := by
  rw [norm_pow, norm_pow]
  exact pow_le_pow_of_le_one (norm_nonneg q) hq.le (triangular_le_sq n)























/-! ## The zero-base endpoint -/

/-- Every positive-index left summand vanishes at `q=0`. -/
theorem leftTerm_q_zero_succ (a : ℂ) (n : ℕ) :
    leftTerm a 0 (n + 1) = 0 := by
  simp [leftTerm]





/-- The source-left series has value one at zero base. -/
@[simp] theorem leftSeries_q_zero (a : ℂ) :
    leftSeries a 0 = 1 := by
  rw [leftSeries, tsum_eq_single 0]
  · simp [leftTerm]
  · intro n hn
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
    exact leftTerm_q_zero_succ a n





/-! ## Analytic continuation -/

















end RNotes.PartII.Chapter01.Entry_1_4_6

end

section
set_option autoImplicit true
set_option relaxedAutoImplicit true

/-!
# Part II, Entry 1.4.7

The displayed identity is contiguous to Entry 1.4.6.  Shifting the free
parameter from `a` to `a*q` and using the first-factor recurrence for finite
and infinite q-Pochhammer products gives the new left side.  On the right,
the even branch reduces termwise, while the odd branch reduces by a
telescoping contiguous relation.  This avoids repeating the three singular
limits used in the book's proof.
-/

namespace RNotes.PartII.Chapter01.Entry_1_4_7

open RNotes
open scoped Topology

/-- The chapter-wide convention `‖q‖ < 1`. -/
def sourceDomain (q : ℂ) : Prop :=
  ‖q‖ < 1

/-- The summand on the left side of Entry 1.4.7. -/
noncomputable def leftTerm (a q : ℂ) (n : ℕ) : ℂ :=
  RNotes.Upstream.finiteQPoch (a * q) q n * q ^ (n * (n + 1)) /
    RNotes.Upstream.finiteQPoch (q ^ 2) (q ^ 2) n

/-- The series on the left side. -/
noncomputable def leftSeries (a q : ℂ) : ℂ :=
  ∑' n : ℕ, leftTerm a q n











/-! ## Absolute convergence -/

/-- The left series from Entry 1.4.6 is absolutely summable. -/
theorem previousLeftSeries_summable (a q : ℂ) (hq : sourceDomain q) :
    Summable (Entry_1_4_6.leftTerm a q) := by
  have hq2 := Heine.norm_sq_lt_one q hq
  obtain ⟨C, hC⟩ :=
    Entry_1_4_3.exists_finiteQPoch_inv_norm_bound
      (q ^ 2) (q ^ 2) hq2
      (qPochhammerInfinity_ne_zero_of_norm_lt_one
        (q ^ 2) (q ^ 2) hq2 hq2)
  have hC0 : 0 ≤ C :=
    (norm_nonneg
      (RNotes.Upstream.finiteQPoch (q ^ 2) (q ^ 2) 0)⁻¹).trans (hC 0)
  let R : ℝ := ‖a‖
  let K : ℝ := 1 + R * ‖q‖
  have hR0 : 0 ≤ R := by dsimp [R]; positivity
  have hK0 : 0 ≤ K := by dsimp [K]; positivity
  have hmajor :
      Summable (fun n : ℕ =>
        C * (K ^ n * ‖q ^ RNotesQseries.triangular n‖)) :=
    (EntirePochSeries.summable_pow_mul_triangular K q hK0 hq).mul_left C
  apply hmajor.of_norm_bounded
  intro n
  have hfinite :=
    EntirePochSeries.norm_finiteQPoch_parameter_le
      q q a R hq hR0 (by rfl) n
  have htail := Entry_1_4_6.norm_sqPower_le_triangularPower q hq n
  rw [Entry_1_4_6.leftTerm, div_eq_mul_inv, norm_mul, norm_mul]
  calc
    ‖RNotes.Upstream.finiteQPoch (a * q) q n‖ * ‖q ^ n ^ 2‖ *
          ‖(RNotes.Upstream.finiteQPoch (q ^ 2) (q ^ 2) n)⁻¹‖ ≤
        K ^ n * ‖q ^ RNotesQseries.triangular n‖ * C := by
      gcongr
      exact hC n
    _ = C * (K ^ n *
        ‖q ^ RNotesQseries.triangular n‖) := by ring

/-- The left series of Entry 1.4.7 is absolutely summable. -/
theorem leftSeries_summable (a q : ℂ) (hq : sourceDomain q) :
    Summable (leftTerm a q) := by
  apply (previousLeftSeries_summable a q hq).norm.of_norm_bounded
  intro n
  have hpow : n * (n + 1) = n ^ 2 + n := by ring
  have hqpow : ‖q ^ n‖ ≤ 1 := by
    rw [norm_pow]
    exact pow_le_one₀ (norm_nonneg q) hq.le
  have hterm :
      leftTerm a q n = Entry_1_4_6.leftTerm a q n * q ^ n := by
    unfold leftTerm Entry_1_4_6.leftTerm
    rw [hpow, pow_add]
    ring
  rw [hterm, norm_mul]
  exact mul_le_of_le_one_right (norm_nonneg _) hqpow









/-! ## Contiguous reduction to Entry 1.4.6 -/







/-! ## The even branch -/









/-! ## The odd branch -/



















/-! ## Assembly on the nonzero locus -/



/-! ## Removable endpoints -/













/-- Every positive-index left summand vanishes at `q=0`. -/
theorem leftTerm_q_zero_succ (a : ℂ) (n : ℕ) :
    leftTerm a 0 (n + 1) = 0 := by
  simp [leftTerm]





/-- The left series has value one at zero base. -/
@[simp] theorem leftSeries_q_zero (a : ℂ) : leftSeries a 0 = 1 := by
  rw [leftSeries, tsum_eq_single 0]
  · simp [leftTerm]
  · intro n hn
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
    exact leftTerm_q_zero_succ a n







end RNotes.PartII.Chapter01.Entry_1_4_7

end

section
set_option autoImplicit true
set_option relaxedAutoImplicit true

/-!
# Part II, Entry 1.4.8

The printed identity separates a single transformed series into its even and
odd indices.  Two analytic qualifications are implicit in the source.  The
geometric variable is `a*q`, so the displayed right series requires
`‖a*q‖ < 1`; moreover, the finite products involving `b` may vanish.  We keep
the literal quotient formula on its regular locus and also prove the natural
extension obtained by cancelling each outside infinite product against its
corresponding finite denominator.

The proof of the extended identity expands the shifted products by Euler's
series and interchanges an absolutely convergent double sum.  Each column is
then summed by the q-binomial theorem.  Splitting the resulting unified series
by parity recovers the two branches printed in the book.
-/

namespace RNotes.PartII.Chapter01.Entry_1_4_8

open RNotes
open Filter
open scoped Topology

/-! ## Source and corrected formulations -/

/-- The chapter-wide convention `‖q‖ < 1`, which is the only bound stated
for Entry 1.4.8 itself. -/
def chapterDomain (q : ℂ) : Prop :=
  ‖q‖ < 1

/-- The analytic domain on which the geometric right-hand series converges. -/
def correctedDomain (a q : ℂ) : Prop :=
  chapterDomain q ∧ ‖a * q‖ < 1



/-- The quadratically decaying summand on the source left side. -/
noncomputable def leftTerm (a b q : ℂ) (n : ℕ) : ℂ :=
  RNotes.Upstream.finiteQPoch (a * q) q n * b ^ n * q ^ (n ^ 2) /
    RNotes.Upstream.finiteQPoch (q ^ 2) (q ^ 2) n

/-- The source left series. -/
noncomputable def leftSeries (a b q : ℂ) : ℂ :=
  ∑' n : ℕ, leftTerm a b q n























/-! ## The defect in the printed parameter domain -/



/-! ## Absolute convergence -/

/-- The source left series is absolutely summable for every `a,b` when
`‖q‖ < 1`; its quadratic q-power absorbs the exponential finite product and
the factor `b^n`. -/
theorem leftSeries_summable (a b q : ℂ) (hq : chapterDomain q) :
    Summable (leftTerm a b q) := by
  have hq2 := Heine.norm_sq_lt_one q hq
  obtain ⟨C, hC⟩ :=
    Entry_1_4_3.exists_finiteQPoch_inv_norm_bound
      (q ^ 2) (q ^ 2) hq2
      (qPochhammerInfinity_ne_zero_of_norm_lt_one
        (q ^ 2) (q ^ 2) hq2 hq2)
  have hC0 : 0 ≤ C :=
    (norm_nonneg
      (RNotes.Upstream.finiteQPoch (q ^ 2) (q ^ 2) 0)⁻¹).trans (hC 0)
  let R : ℝ := ‖a‖
  let K : ℝ := (1 + R * ‖q‖) * ‖b‖
  have hR0 : 0 ≤ R := by dsimp [R]; positivity
  have hK0 : 0 ≤ K := by dsimp [K]; positivity
  have hmajor :
      Summable (fun n : ℕ =>
        C * (K ^ n *
          ‖q ^ RNotesQseries.triangular n‖)) :=
    (EntirePochSeries.summable_pow_mul_triangular K q hK0 hq).mul_left C
  apply hmajor.of_norm_bounded
  intro n
  have hfinite :=
    EntirePochSeries.norm_finiteQPoch_parameter_le
      q q a R hq hR0 (by rfl) n
  have htail := Entry_1_4_6.norm_sqPower_le_triangularPower q hq n
  rw [leftTerm, div_eq_mul_inv, norm_mul, norm_mul, norm_mul, norm_pow]
  calc
    ‖RNotes.Upstream.finiteQPoch (a * q) q n‖ * ‖b‖ ^ n *
          ‖q ^ (n ^ 2)‖ *
          ‖(RNotes.Upstream.finiteQPoch (q ^ 2) (q ^ 2) n)⁻¹‖ ≤
        ((1 + R * ‖q‖) ^ n * ‖b‖ ^ n) *
          ‖q ^ RNotesQseries.triangular n‖ * C := by
      gcongr
      exact hC n
    _ = C * (K ^ n *
          ‖q ^ RNotesQseries.triangular n‖) := by
      dsimp [K]
      rw [mul_pow]
      ring

/-- Euler's parameter series is absolutely summable on every complex
parameter when the base lies in the open unit disk. -/
theorem eulerParameterSeries_summable (Q c : ℂ) (hQ : ‖Q‖ < 1) :
    Summable (Entry_1_4_6.eulerParameterTerm Q c) := by
  obtain ⟨C, hC⟩ :=
    Entry_1_4_3.exists_finiteQPoch_inv_norm_bound Q Q hQ
      (eulerPochhammerInfinity_ne_zero Q hQ)
  have hC0 : 0 ≤ C :=
    (norm_nonneg (RNotes.Upstream.finiteQPoch Q Q 0)⁻¹).trans (hC 0)
  have hmajor :
      Summable (fun n : ℕ =>
        C * (‖c‖ ^ n *
          ‖Q ^ RNotesQseries.triangular n‖)) :=
    (EntirePochSeries.summable_pow_mul_triangular
      ‖c‖ Q (norm_nonneg c) hQ).mul_left C
  apply hmajor.of_norm_bounded
  intro n
  rw [Entry_1_4_6.eulerParameterTerm, div_eq_mul_inv,
    norm_mul, norm_mul, norm_pow]
  calc
    ‖c‖ ^ n * ‖Q ^ RNotesQseries.triangular n‖ *
          ‖(RNotes.Upstream.finiteQPoch Q Q n)⁻¹‖ ≤
        ‖c‖ ^ n * ‖Q ^ RNotesQseries.triangular n‖ * C := by
      gcongr
      exact hC n
    _ = C * (‖c‖ ^ n *
          ‖Q ^ RNotesQseries.triangular n‖) := by ring

/-! ## The absolutely convergent double series -/





/-- The double-series term obtained by expanding the shifted product in a
unified summand.  The first index is Euler's index and the second is the
q-binomial index. -/
noncomputable def doubleTerm (a b q : ℂ) (m k : ℕ) : ℂ :=
  Entry_1_4_6.eulerParameterTerm (q ^ 2) (b / q) m *
    qBinomialTerm 0 q ((a * q) * q ^ m) k

/-- The mixed q-power can be assigned to either index.  This is the algebraic
step that changes rows of the double series into shifted Euler products. -/
theorem doubleTerm_rearrange (a b q : ℂ) (m k : ℕ) :
    doubleTerm a b q m k =
      qBinomialTerm 0 q (a * q) k *
        Entry_1_4_6.eulerParameterTerm
          (q ^ 2) ((b / q) * q ^ k) m := by
  unfold doubleTerm qBinomialTerm Entry_1_4_6.eulerParameterTerm
  rw [mul_pow, mul_pow]
  have hpower : (q ^ m) ^ k = (q ^ k) ^ m := by
    rw [← pow_mul, ← pow_mul, Nat.mul_comm]
  rw [hpower]
  ring

/-- The double series is absolutely summable.  Euler's quadratic decay
controls its first index and `‖a*q‖ < 1` controls its second; the mixed power
of `q` only decreases the norm. -/
theorem doubleTerm_summable (a b q : ℂ)
    (hsource : correctedDomain a q) :
    Summable (Function.uncurry (doubleTerm a b q)) := by
  have hq := hsource.1
  have hq2 := Heine.norm_sq_lt_one q hq
  have hEuler := eulerParameterSeries_summable (q ^ 2) (b / q) hq2
  obtain ⟨C, hC⟩ := exists_qBinomialCoefficient_norm_bound 0 q hq
  have hC0 : 0 ≤ C :=
    (norm_nonneg (qBinomialCoefficient 0 q 0)).trans (hC 0)
  have hgeom : Summable (fun k : ℕ => C * ‖a * q‖ ^ k) :=
    (summable_geometric_of_lt_one (norm_nonneg (a * q)) hsource.2).mul_left C
  have hmajor :
      Summable (fun p : ℕ × ℕ =>
        ‖Entry_1_4_6.eulerParameterTerm (q ^ 2) (b / q) p.1‖ *
          (C * ‖a * q‖ ^ p.2)) :=
    hEuler.norm.mul_of_nonneg hgeom
      (fun _ => norm_nonneg _)
      (fun k => mul_nonneg hC0 (pow_nonneg (norm_nonneg (a * q)) k))
  apply hmajor.of_norm_bounded
  rintro ⟨m, k⟩
  have hqpow : ‖q‖ ^ (m * k) ≤ 1 :=
    pow_le_one₀ (norm_nonneg q) hq.le
  have hargument : ‖(a * q) * q ^ m‖ ^ k ≤ ‖a * q‖ ^ k := by
    rw [norm_mul, norm_pow, mul_pow]
    calc
      ‖a * q‖ ^ k * (‖q‖ ^ m) ^ k =
          ‖a * q‖ ^ k * ‖q‖ ^ (m * k) := by rw [← pow_mul]
      _ ≤ ‖a * q‖ ^ k * 1 :=
        mul_le_mul_of_nonneg_left hqpow
          (pow_nonneg (norm_nonneg (a * q)) k)
      _ = ‖a * q‖ ^ k := by ring
  rw [Function.uncurry_apply_pair, doubleTerm, norm_mul,
    qBinomialTerm, norm_mul, norm_pow]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul (hC k) hargument
      (pow_nonneg (norm_nonneg _) k) hC0)
    (norm_nonneg _)









/-! ## Parity split and denominator-cleared identity -/











/-! ## The zero-base endpoint -/

/-- Every positive-index source-left summand vanishes at `q=0`. -/
theorem leftTerm_q_zero_succ (a b : ℂ) (n : ℕ) :
    leftTerm a b 0 (n + 1) = 0 := by
  simp [leftTerm]

/-- The source-left series has value one at zero base. -/
@[simp] theorem leftSeries_q_zero (a b : ℂ) :
    leftSeries a b 0 = 1 := by
  rw [leftSeries, tsum_eq_single 0]
  · simp [leftTerm]
  · intro n hn
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
    exact leftTerm_q_zero_succ a b n













/-! ## Quotient theorem and comparison with the printed formula -/



























end RNotes.PartII.Chapter01.Entry_1_4_8

end

section
set_option autoImplicit true
set_option relaxedAutoImplicit true

/-!
# Chapter 2 — Part I: First proof of Jacobi's triple product (functional equation)

(Hei-Chi Chan, *An Invitation to q-Series*, Ch 2, pp. 5–10.)

Chapter 2 proves Jacobi's triple product identity by exhibiting a function
that satisfies a functional equation `F(qz) = (1 + z) F(z)` and pinning it
down via growth/uniqueness arguments.

Truncated forms of the product and bilateral series are defined here as
recursive `def`s; the infinite forms `jacobiInfiniteProduct` and
`jacobiInfiniteSeries` use Mathlib's `tprod` and `tsum`. The final identity
`jacobiTripleProduct` is proved in `Chapter03.lean`, where the finite-JTP
machinery needed for the Gaussian-tail argument is available.
-/

namespace RNotesQseries
namespace PartI
namespace Ch02

section Field

variable {R : Type*} [Field R]



















end Field

section InfiniteForms

open Filter
open scoped Topology





































































































































end InfiniteForms

end Ch02
end PartI
end RNotesQseries

end

section
set_option autoImplicit true
set_option relaxedAutoImplicit true

/-!
# Chapter 3 — Part I: Second proof (Gaussian polynomials and the q-binomial theorem)

(Hei-Chi Chan, *An Invitation to q-Series*, Ch 3, pp. 11–20.)

Gaussian (q-binomial) coefficients are defined in `Basic.lean`. This file
states and proves the finite q-binomial theorem
`∏_{k=0}^{n-1} (1 + x q^k) = ∑_{k=0}^n [n choose k]_q q^{k(k-1)/2} x^k`.

The main theorem is proved by induction from the defining q-Pascal recursion
for Gaussian binomial coefficients.
-/

namespace RNotesQseries
namespace PartI
namespace Ch03

section CommRing

variable {R : Type*} [CommRing R]





end CommRing

section CommSemiring

variable {R : Type*} [CommSemiring R]



/-- A single term on the right side of the finite q-binomial theorem. -/
def qBinomialTerm (q x : R) (n k : Nat) : R :=
  gaussianBinom q n k * q ^ (k * (k - 1) / 2) * x ^ k

























@[simp] lemma gaussianBinom_eq_zero_of_lt (q : R) :
    ∀ {n k : Nat}, n < k → gaussianBinom q n k = 0
  | 0, 0, h => by omega
  | 0, Nat.succ k, _ => by rfl
  | Nat.succ n, 0, h => by omega
  | Nat.succ n, Nat.succ k, h => by
      simp [gaussianBinom, gaussianBinom_eq_zero_of_lt q (n := n) (k := Nat.succ k) (by omega),
        gaussianBinom_eq_zero_of_lt q (n := n) (k := k) (by omega)]

@[simp] lemma gaussianBinom_self (q : R) :
    ∀ n : Nat, gaussianBinom q n n = 1
  | 0 => by simp
  | Nat.succ n => by
      simp [gaussianBinom, gaussianBinom_self q n]

lemma gaussianBinom_pascal_alt (q : R) :
    ∀ (n k : Nat), k ≤ n →
      gaussianBinom q (Nat.succ n) (Nat.succ k) =
        q ^ Nat.succ k * gaussianBinom q n (Nat.succ k) +
        gaussianBinom q n k
  | 0, 0, _ => by simp [gaussianBinom]
  | 0, Nat.succ k, hk => by omega
  | Nat.succ n, k, hk => by
      rcases Nat.eq_or_lt_of_le hk with rfl | hklt
      · simp [gaussianBinom]
      · have hkn : k ≤ n := by omega
        cases k with
        | zero =>
            calc
              gaussianBinom q (Nat.succ (Nat.succ n)) 1 =
                  gaussianBinom q (Nat.succ n) 1 + q ^ Nat.succ n := by
                simp [gaussianBinom]
              _ = (q * gaussianBinom q n 1 + 1) + q ^ Nat.succ n := by
                rw [gaussianBinom_pascal_alt q n 0 (by omega)]
                simp
              _ = q * (gaussianBinom q n 1 + q ^ n) + 1 := by
                rw [pow_succ]
                ring
              _ = q ^ 1 * gaussianBinom q (Nat.succ n) 1 +
                  gaussianBinom q (Nat.succ n) 0 := by
                simp [gaussianBinom]
        | succ j =>
            have hjn : j ≤ n := by omega
            have hsjn : Nat.succ j ≤ n := by omega
            have hpow_left :
                q ^ (n - j) * q ^ Nat.succ j = q ^ Nat.succ n := by
              rw [← pow_add]
              congr 1
              omega
            have hpow_right :
                q ^ Nat.succ (Nat.succ j) * q ^ (n - Nat.succ j) =
                  q ^ Nat.succ n := by
              rw [mul_comm, ← pow_add]
              congr 1
              omega
            calc
              gaussianBinom q (Nat.succ (Nat.succ n)) (Nat.succ (Nat.succ j)) =
                  gaussianBinom q (Nat.succ n) (Nat.succ (Nat.succ j)) +
                    q ^ (n - j) * gaussianBinom q (Nat.succ n) (Nat.succ j) := by
                simp [gaussianBinom, Nat.succ_sub_succ_eq_sub]
              _ =
                  (q ^ Nat.succ (Nat.succ j) *
                      gaussianBinom q n (Nat.succ (Nat.succ j)) +
                    gaussianBinom q n (Nat.succ j)) +
                    q ^ (n - j) *
                      (q ^ Nat.succ j * gaussianBinom q n (Nat.succ j) +
                        gaussianBinom q n j) := by
                rw [gaussianBinom_pascal_alt q n (Nat.succ j) hsjn]
                rw [gaussianBinom_pascal_alt q n j hjn]
              _ =
                  q ^ Nat.succ (Nat.succ j) *
                    (gaussianBinom q n (Nat.succ (Nat.succ j)) +
                      q ^ (n - Nat.succ j) * gaussianBinom q n (Nat.succ j)) +
                    (gaussianBinom q n (Nat.succ j) +
                  q ^ (n - j) * gaussianBinom q n j) := by
                repeat rw [mul_add]
                repeat rw [← mul_assoc]
                rw [hpow_left, hpow_right]
                ring
              _ =
                  q ^ Nat.succ (Nat.succ j) *
                      gaussianBinom q (Nat.succ n) (Nat.succ (Nat.succ j)) +
                    gaussianBinom q (Nat.succ n) (Nat.succ j) := by
                simp [gaussianBinom]

lemma gaussianBinom_symm (q : R) :
    ∀ n k, k ≤ n → gaussianBinom q n k = gaussianBinom q n (n - k)
  | 0, 0, _ => by simp
  | 0, Nat.succ k, hk => by omega
  | Nat.succ n, 0, _ => by simp
  | Nat.succ n, Nat.succ k, hk => by
      rcases Nat.eq_or_lt_of_le hk with hk_eq | hklt
      · have : k = n := by omega
        subst k
        simp
      · have hkn : k ≤ n := by omega
        rw [gaussianBinom]
        rw [show Nat.succ n - Nat.succ k = n - k by omega]
        cases hdiff : n - k with
        | zero =>
            omega
        | succ d =>
            rw [gaussianBinom_pascal_alt q n d (by omega)]
            have hsym_k : gaussianBinom q n k = gaussianBinom q n (n - k) :=
              gaussianBinom_symm q n k hkn
            have hsym_succ :
                gaussianBinom q n (Nat.succ k) = gaussianBinom q n d := by
              rw [gaussianBinom_symm q n (Nat.succ k) (by omega)]
              rw [show n - Nat.succ k = d by omega]
            have hsym_k' :
                gaussianBinom q n k = gaussianBinom q n (Nat.succ d) := by
              simpa [hdiff] using hsym_k
            rw [hsym_succ, hsym_k']
            rw [pow_succ]
            ring

lemma qBinomialTerm_zero (q x : R) (n : Nat) :
    qBinomialTerm q x n 0 = 1 := by
  simp [qBinomialTerm]























end CommSemiring

section CommRing

variable {R : Type*} [CommRing R]

lemma qPochhammer_eq_pred_mul (q : R) {n : Nat} (hn : 0 < n) :
    qPochhammer q n = qPochhammer q (n - 1) * (1 - q ^ n) := by
  cases n with
  | zero => omega
  | succ n =>
      simp

/-- Gaussian binomial closed form in product form:
`[n,m]_q (q;q)_m (q;q)_{n-m} = (q;q)_n`. -/
theorem gaussianBinom_mul_qPochhammer_eq (q : R) :
    ∀ n m, m ≤ n →
      gaussianBinom q n m * qPochhammer q m * qPochhammer q (n - m) =
        qPochhammer q n
  | 0, m, hm => by
      have : m = 0 := by omega
      subst m
      simp
  | Nat.succ n, 0, _ => by
      simp
  | Nat.succ n, Nat.succ k, hkm => by
      rcases Nat.eq_or_lt_of_le (Nat.le_of_succ_le_succ hkm) with hk_eq | hk_lt
      · subst k
        simp [gaussianBinom_self]
      · have hskn : Nat.succ k ≤ n := by omega
        have hkn : k ≤ n := by omega
        have hleft := gaussianBinom_mul_qPochhammer_eq q n (Nat.succ k) hskn
        have hright := gaussianBinom_mul_qPochhammer_eq q n k hkn
        have hsub_succ : Nat.succ n - Nat.succ k = n - k := by omega
        have hsub_pred : n - Nat.succ k = n - k - 1 := by omega
        have hpoch_tail :
            qPochhammer q (n - k) =
              qPochhammer q (n - Nat.succ k) * (1 - q ^ (n - k)) := by
          rw [qPochhammer_eq_pred_mul q (n := n - k) (by omega)]
          rw [hsub_pred]
        have hpow :
            q ^ (n - k) * q ^ Nat.succ k = q ^ Nat.succ n := by
          rw [← pow_add]
          congr 1
          omega
        simp only [gaussianBinom, hsub_succ, qPochhammer_succ]
        rw [hpoch_tail]
        calc
          (gaussianBinom q n (Nat.succ k) + q ^ (n - k) * gaussianBinom q n k) *
                (qPochhammer q k * (1 - q ^ Nat.succ k)) *
                (qPochhammer q (n - Nat.succ k) * (1 - q ^ (n - k))) =
              (gaussianBinom q n (Nat.succ k) * qPochhammer q (Nat.succ k) *
                    qPochhammer q (n - Nat.succ k)) * (1 - q ^ (n - k)) +
                q ^ (n - k) *
                  (gaussianBinom q n k * qPochhammer q k * qPochhammer q (n - k)) *
                  (1 - q ^ Nat.succ k) := by
            rw [qPochhammer_succ, hpoch_tail]
            ring
          _ = qPochhammer q n * (1 - q ^ (n - k)) +
                q ^ (n - k) * qPochhammer q n * (1 - q ^ Nat.succ k) := by
            rw [hleft, hright]
          _ = qPochhammer q n * (1 - q ^ Nat.succ n) := by
            calc
              qPochhammer q n * (1 - q ^ (n - k)) +
                    q ^ (n - k) * qPochhammer q n * (1 - q ^ Nat.succ k) =
                  qPochhammer q n * (1 - q ^ (n - k) * q ^ Nat.succ k) := by
                ring
              _ = qPochhammer q n * (1 - q ^ Nat.succ n) := by
                rw [hpow]
          _ = qPochhammer q (Nat.succ n) := by
            rw [qPochhammer_succ]

















end CommRing

section ComplexLimits

open Filter
open scoped Topology





























































end ComplexLimits

section FiniteJTP

open Filter
open scoped Topology

variable {R : Type*} [Field R]

























/-! ### Summand and sum identities for the finite Jacobi triple product -/











































end FiniteJTP

end Ch03

namespace Ch02



end Ch02

end PartI
end RNotesQseries

end

section
set_option autoImplicit true
set_option relaxedAutoImplicit true

/-!
# Audited Jacobi triple-product facade

This module isolates the large Chapter 3 dependency.  The public theorem below
is the only upstream analytic result used by the direct Ramanujan-theta bridge.
-/

namespace RNotes.Upstream









end RNotes.Upstream

end

section
set_option autoImplicit true
set_option relaxedAutoImplicit true

/-!
# Direct Jacobi triple product for Ramanujan's `f(a,b)`

The public representation stays in the direct two-parameter notation.  A
square root of `a*b` is chosen only inside the proof that transports the
audited `q,z` Jacobi triple product; the term and product calculations
eliminate that choice.
-/

namespace RNotes











end RNotes

end

section
set_option autoImplicit true
set_option relaxedAutoImplicit true

/-!
# Part II, Entry 1.4.9

The source writes `phi(-q)` for `f(-q,-q)` and states

`phi(-q) * sum n, q^(n(n+1)/2) / (q;q)_n^2
  = sum n, (-1)^n q^(n(n+1)/2) / (q^2;q^2)_n`.

We prove the equivalent product-multiplied identity used in the source's
second proof.  Splitting each outside infinite product at `n` leaves a shifted
tail.  Euler expansion of that tail produces an absolutely summable double
series.  The two sides differ only by interchanging its indices.
-/

namespace RNotes.PartII.Chapter01.Entry_1_4_9

open RNotes
open scoped Topology

/-! ## Source statement -/

/-- The chapter-wide convention `‖q‖ < 1`. -/
def chapterDomain (q : ℂ) : Prop :=
  ‖q‖ < 1



/-- The summand multiplied by `phi(-q)` in Entry 1.4.9. -/
noncomputable def leftTerm (q : ℂ) (n : ℕ) : ℂ :=
  q ^ RNotesQseries.triangular n /
    (RNotes.Upstream.finiteQPoch q q n) ^ 2



/-- The summand on the right side of Entry 1.4.9. -/
noncomputable def rightTerm (q : ℂ) (n : ℕ) : ℂ :=
  (-1 : ℂ) ^ n * q ^ RNotesQseries.triangular n /
    RNotes.Upstream.finiteQPoch (q ^ 2) (q ^ 2) n







/-! ## The symmetric double series -/

/-- The double-series kernel.  The sign is attached to the second index;
interchanging the indices moves it to the first index. -/
noncomputable def doubleTerm (q : ℂ) (n m : ℕ) : ℂ :=
  Entry_1_4_6.eulerParameterTerm q 1 n *
    Entry_1_4_6.eulerParameterTerm q (-1) m * q ^ (n * m)

/-- A row of the double series is Euler's expansion of
`(q^(n+1);q)_infinity`. -/
theorem doubleTerm_eq_leftEulerTerm (q : ℂ) (n m : ℕ) :
    doubleTerm q n m =
      Entry_1_4_6.eulerParameterTerm q 1 n *
        Entry_1_4_6.eulerParameterTerm q (-(q ^ n)) m := by
  unfold doubleTerm Entry_1_4_6.eulerParameterTerm
  have hpower : (-(q ^ n)) ^ m = (-1 : ℂ) ^ m * q ^ (n * m) := by
    rw [show -(q ^ n) = (-1 : ℂ) * q ^ n by ring, mul_pow, ← pow_mul]
  rw [hpower]
  simp only [one_pow]
  ring

/-- After swapping the indices, a row is Euler's expansion of
`(-q^(n+1);q)_infinity`. -/
theorem doubleTerm_swap_eq_rightEulerTerm (q : ℂ) (n m : ℕ) :
    doubleTerm q m n =
      Entry_1_4_6.eulerParameterTerm q (-1) n *
        Entry_1_4_6.eulerParameterTerm q (q ^ n) m := by
  unfold doubleTerm Entry_1_4_6.eulerParameterTerm
  have hpower : q ^ (m * n) = (q ^ n) ^ m := by
    rw [← pow_mul, Nat.mul_comm]
  rw [hpower]
  simp only [one_pow]
  ring

/-- The double series is absolutely summable.  Its two Euler factors have
quadratic decay, while the mixed power `q^(n*m)` has norm at most one. -/
theorem doubleTerm_summable (q : ℂ) (hq : chapterDomain q) :
    Summable (Function.uncurry (doubleTerm q)) := by
  have hOne := Entry_1_4_8.eulerParameterSeries_summable q 1 hq
  have hNeg := Entry_1_4_8.eulerParameterSeries_summable q (-1) hq
  have hmajor :
      Summable (fun p : ℕ × ℕ =>
        ‖Entry_1_4_6.eulerParameterTerm q 1 p.1‖ *
          ‖Entry_1_4_6.eulerParameterTerm q (-1) p.2‖) :=
    hOne.norm.mul_of_nonneg hNeg.norm
      (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)
  apply hmajor.of_norm_bounded
  rintro ⟨n, m⟩
  have hqpow : ‖q‖ ^ (n * m) ≤ 1 :=
    pow_le_one₀ (norm_nonneg q) hq.le
  rw [Function.uncurry_apply_pair, doubleTerm, norm_mul, norm_mul, norm_pow]
  calc
    ‖Entry_1_4_6.eulerParameterTerm q 1 n‖ *
          ‖Entry_1_4_6.eulerParameterTerm q (-1) m‖ * ‖q‖ ^ (n * m) ≤
        (‖Entry_1_4_6.eulerParameterTerm q 1 n‖ *
          ‖Entry_1_4_6.eulerParameterTerm q (-1) m‖) * 1 :=
      mul_le_mul_of_nonneg_left hqpow (by positivity)
    _ = ‖Entry_1_4_6.eulerParameterTerm q 1 n‖ *
          ‖Entry_1_4_6.eulerParameterTerm q (-1) m‖ := by ring

/-- Evaluation of a row by Euler's product formula. -/
theorem leftRow_eq (q : ℂ) (hq : chapterDomain q) (n : ℕ) :
    (∑' m : ℕ, doubleTerm q n m) =
      Entry_1_4_6.eulerParameterTerm q 1 n *
        qPochhammerInfinity (q ^ (n + 1)) q := by
  calc
    (∑' m : ℕ, doubleTerm q n m) =
        ∑' m : ℕ,
          Entry_1_4_6.eulerParameterTerm q 1 n *
            Entry_1_4_6.eulerParameterTerm q (-(q ^ n)) m :=
      tsum_congr (doubleTerm_eq_leftEulerTerm q n)
    _ = Entry_1_4_6.eulerParameterTerm q 1 n *
          Entry_1_4_6.eulerParameterSeries q (-(q ^ n)) := by
      rw [Entry_1_4_6.eulerParameterSeries, tsum_mul_left]
    _ = Entry_1_4_6.eulerParameterTerm q 1 n *
          qPochhammerInfinity (-(-(q ^ n)) * q) q := by
      rw [Entry_1_4_6.eulerParameterSeries_eq_product q (-(q ^ n)) hq]
    _ = Entry_1_4_6.eulerParameterTerm q 1 n *
          qPochhammerInfinity (q ^ (n + 1)) q := by
      rw [show -(-(q ^ n)) * q = q ^ (n + 1) by
        rw [neg_neg, pow_succ']
        ring]

/-- Evaluation of a row after interchanging the two indices. -/
theorem rightRow_eq (q : ℂ) (hq : chapterDomain q) (n : ℕ) :
    (∑' m : ℕ, doubleTerm q m n) =
      Entry_1_4_6.eulerParameterTerm q (-1) n *
        qPochhammerInfinity (-(q ^ (n + 1))) q := by
  calc
    (∑' m : ℕ, doubleTerm q m n) =
        ∑' m : ℕ,
          Entry_1_4_6.eulerParameterTerm q (-1) n *
            Entry_1_4_6.eulerParameterTerm q (q ^ n) m :=
      tsum_congr (doubleTerm_swap_eq_rightEulerTerm q n)
    _ = Entry_1_4_6.eulerParameterTerm q (-1) n *
          Entry_1_4_6.eulerParameterSeries q (q ^ n) := by
      rw [Entry_1_4_6.eulerParameterSeries, tsum_mul_left]
    _ = Entry_1_4_6.eulerParameterTerm q (-1) n *
          qPochhammerInfinity (-(q ^ n) * q) q := by
      rw [Entry_1_4_6.eulerParameterSeries_eq_product q (q ^ n) hq]
    _ = Entry_1_4_6.eulerParameterTerm q (-1) n *
          qPochhammerInfinity (-(q ^ (n + 1))) q := by
      rw [show -(q ^ n) * q = -(q ^ (n + 1)) by rw [pow_succ']; ring]

/-! ## Finite-prefix bridges -/

/-- Multiplying a left summand by `(q;q)_infinity` gives a row of the
double series. -/
theorem leftProductTerm_eq_row (q : ℂ) (hq : chapterDomain q) (n : ℕ) :
    qPochhammerInfinity q q * leftTerm q n =
      ∑' m : ℕ, doubleTerm q n m := by
  have hsplit := qPochhammerInfinity_eq_finite_mul_shift q q hq n
  have hfinite := finiteEulerPochhammer_ne_zero q hq n
  rw [leftRow_eq q hq n, hsplit]
  unfold leftTerm Entry_1_4_6.eulerParameterTerm
  rw [show q * q ^ n = q ^ (n + 1) by rw [pow_succ']]
  field_simp [hfinite]
  ring

/-- The finite denominator on the right is the product
`(q;q)_n*(-q;q)_n`. -/
theorem rightFiniteDenominator (q : ℂ) (n : ℕ) :
    RNotes.Upstream.finiteQPoch (q ^ 2) (q ^ 2) n =
      RNotes.Upstream.finiteQPoch q q n *
        RNotes.Upstream.finiteQPoch (-q) q n :=
  (Entry_1_4_2.finite_euler_mul_neg q n).symm

/-- Multiplying a right summand by `(-q;q)_infinity` gives a row after
interchanging the two double-series indices. -/
theorem rightProductTerm_eq_row (q : ℂ) (hq : chapterDomain q) (n : ℕ) :
    qPochhammerInfinity (-q) q * rightTerm q n =
      ∑' m : ℕ, doubleTerm q m n := by
  have hsplit := qPochhammerInfinity_eq_finite_mul_shift (-q) q hq n
  have hq2 : ‖q ^ 2‖ < 1 := Heine.norm_sq_lt_one q hq
  have hfinite := finiteEulerPochhammer_ne_zero q hq n
  have hfinite2 := finiteEulerPochhammer_ne_zero (q ^ 2) hq2 n
  have hfiniteNeg : RNotes.Upstream.finiteQPoch (-q) q n ≠ 0 := by
    intro hz
    have hmul := Entry_1_4_2.finite_euler_mul_neg q n
    rw [hz, mul_zero] at hmul
    exact hfinite2 hmul.symm
  rw [rightRow_eq q hq n, hsplit]
  unfold rightTerm Entry_1_4_6.eulerParameterTerm
  rw [show -q * q ^ n = -(q ^ (n + 1)) by rw [pow_succ']; ring,
    rightFiniteDenominator]
  field_simp [hfinite, hfiniteNeg, hfinite2]

/-! ## Convergence and the product-multiplied identity -/

/-- The source-left series is absolutely summable. -/
theorem leftSeries_summable (q : ℂ) (hq : chapterDomain q) :
    Summable (leftTerm q) := by
  have hrows := (doubleTerm_summable q hq).prod
  have hscaled :
      Summable (fun n : ℕ => qPochhammerInfinity q q * leftTerm q n) :=
    hrows.congr fun n => (leftProductTerm_eq_row q hq n).symm
  exact (summable_mul_left_iff (eulerPochhammerInfinity_ne_zero q hq)).mp hscaled

/-- The source-right series is absolutely summable. -/
theorem rightSeries_summable (q : ℂ) (hq : chapterDomain q) :
    Summable (rightTerm q) := by
  have hrows :
      Summable (fun n : ℕ => ∑' m : ℕ, doubleTerm q m n) := by
    simpa [Function.comp_def] using
      (doubleTerm_summable q hq).prod_symm.prod
  have hneg : qPochhammerInfinity (-q) q ≠ 0 :=
    qPochhammerInfinity_ne_zero_of_norm_lt_one (-q) q (by simpa) hq
  have hscaled :
      Summable (fun n : ℕ => qPochhammerInfinity (-q) q * rightTerm q n) :=
    hrows.congr fun n => (rightProductTerm_eq_row q hq n).symm
  exact (summable_mul_left_iff hneg).mp hscaled



/-! ## Ramanujan's theta notation and the source identity -/









end RNotes.PartII.Chapter01.Entry_1_4_9

end

section
set_option autoImplicit true
set_option relaxedAutoImplicit true

/-!
# Part II, Entry 1.4.10

The source states

`sum n, q^n / (q;q)_n^2
  = (sum n, (-1)^n q^(n(n+1)/2)) / (q;q)_infinity^2`.

We prove its denominator-cleared form by expanding a shifted Euler product.
The resulting absolutely summable double series may be summed first by rows
or first by columns.  Finite-prefix factorization evaluates both orders and
leaves exactly the partial-theta series printed by the source.
-/

namespace RNotes.PartII.Chapter01.Entry_1_4_10

open RNotes
open scoped Topology

/-! ## Source statement -/

/-- The chapter-wide convention `‖q‖ < 1`. -/
def chapterDomain (q : ℂ) : Prop :=
  ‖q‖ < 1

/-- The summand on the left side of Entry 1.4.10. -/
noncomputable def leftTerm (q : ℂ) (n : ℕ) : ℂ :=
  q ^ n / (RNotes.Upstream.finiteQPoch q q n) ^ 2



/-- The partial-theta summand in the numerator on the right. -/
noncomputable def rightTerm (q : ℂ) (n : ℕ) : ℂ :=
  (-1 : ℂ) ^ n * q ^ RNotesQseries.triangular n







/-! ## The common double series -/

/-- The double-series kernel obtained by expanding the shifted Euler tail. -/
noncomputable def doubleTerm (q : ℂ) (n m : ℕ) : ℂ :=
  qBinomialTerm 0 q q n *
    Entry_1_4_6.eulerParameterTerm q (-1) m * q ^ (n * m)

/-- A row is an Euler parameter series for `(q^(n+1);q)_infinity`. -/
theorem doubleTerm_eq_eulerRowTerm (q : ℂ) (n m : ℕ) :
    doubleTerm q n m =
      qBinomialTerm 0 q q n *
        Entry_1_4_6.eulerParameterTerm q (-(q ^ n)) m := by
  unfold doubleTerm Entry_1_4_6.eulerParameterTerm
  have hpower : (-(q ^ n)) ^ m = (-1 : ℂ) ^ m * q ^ (n * m) := by
    rw [show -(q ^ n) = (-1 : ℂ) * q ^ n by ring, mul_pow, ← pow_mul]
  rw [hpower]
  ring

/-- A column is a q-binomial series with argument `q^(m+1)`. -/
theorem doubleTerm_eq_qBinomialColumnTerm (q : ℂ) (n m : ℕ) :
    doubleTerm q n m =
      Entry_1_4_6.eulerParameterTerm q (-1) m *
        qBinomialTerm 0 q (q ^ (m + 1)) n := by
  have hpower : (q ^ (m + 1)) ^ n = q ^ n * q ^ (n * m) := by
    rw [← pow_mul, ← pow_add]
    congr 1
    ring
  unfold doubleTerm qBinomialTerm qBinomialCoefficient
  rw [Entry_1_3_2.finiteQPoch_zero_parameter, hpower]
  ring

/-- The common double series is absolutely summable. -/
theorem doubleTerm_summable (q : ℂ) (hq : chapterDomain q) :
    Summable (Function.uncurry (doubleTerm q)) := by
  have hBinomial := qBinomialSeries_summable 0 q q hq hq
  have hEuler := Entry_1_4_8.eulerParameterSeries_summable q (-1) hq
  have hmajor :
      Summable (fun p : ℕ × ℕ =>
        ‖qBinomialTerm 0 q q p.1‖ *
          ‖Entry_1_4_6.eulerParameterTerm q (-1) p.2‖) :=
    hBinomial.norm.mul_of_nonneg hEuler.norm
      (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)
  apply hmajor.of_norm_bounded
  rintro ⟨n, m⟩
  have hqpow : ‖q‖ ^ (n * m) ≤ 1 :=
    pow_le_one₀ (norm_nonneg q) hq.le
  rw [Function.uncurry_apply_pair, doubleTerm, norm_mul, norm_mul, norm_pow]
  calc
    ‖qBinomialTerm 0 q q n‖ *
          ‖Entry_1_4_6.eulerParameterTerm q (-1) m‖ * ‖q‖ ^ (n * m) ≤
        (‖qBinomialTerm 0 q q n‖ *
          ‖Entry_1_4_6.eulerParameterTerm q (-1) m‖) * 1 :=
      mul_le_mul_of_nonneg_left hqpow (by positivity)
    _ = ‖qBinomialTerm 0 q q n‖ *
          ‖Entry_1_4_6.eulerParameterTerm q (-1) m‖ := by ring

/-! ## Row and column evaluations -/

/-- Euler's product formula evaluates each row. -/
theorem row_eq (q : ℂ) (hq : chapterDomain q) (n : ℕ) :
    (∑' m : ℕ, doubleTerm q n m) =
      qBinomialTerm 0 q q n *
        qPochhammerInfinity (q ^ (n + 1)) q := by
  calc
    (∑' m : ℕ, doubleTerm q n m) =
        ∑' m : ℕ,
          qBinomialTerm 0 q q n *
            Entry_1_4_6.eulerParameterTerm q (-(q ^ n)) m :=
      tsum_congr (doubleTerm_eq_eulerRowTerm q n)
    _ = qBinomialTerm 0 q q n *
          Entry_1_4_6.eulerParameterSeries q (-(q ^ n)) := by
      rw [Entry_1_4_6.eulerParameterSeries, tsum_mul_left]
    _ = qBinomialTerm 0 q q n *
          qPochhammerInfinity (-(-(q ^ n)) * q) q := by
      rw [Entry_1_4_6.eulerParameterSeries_eq_product q (-(q ^ n)) hq]
    _ = qBinomialTerm 0 q q n *
          qPochhammerInfinity (q ^ (n + 1)) q := by
      rw [show -(-(q ^ n)) * q = q ^ (n + 1) by
        rw [neg_neg, pow_succ']
        ring]

/-- Finite-prefix factorization identifies a row with one product-weighted
source-left summand. -/
theorem leftProductTerm_eq_row (q : ℂ) (hq : chapterDomain q) (n : ℕ) :
    qPochhammerInfinity q q * leftTerm q n =
      ∑' m : ℕ, doubleTerm q n m := by
  have hsplit := qPochhammerInfinity_eq_finite_mul_shift q q hq n
  have hfinite := finiteEulerPochhammer_ne_zero q hq n
  rw [row_eq q hq n, hsplit]
  unfold leftTerm qBinomialTerm qBinomialCoefficient
  rw [Entry_1_3_2.finiteQPoch_zero_parameter,
    show q * q ^ n = q ^ (n + 1) by rw [pow_succ']]
  field_simp [hfinite]

/-- The q-binomial theorem evaluates each column. -/
theorem column_eq (q : ℂ) (m : ℕ) :
    (∑' n : ℕ, doubleTerm q n m) =
      Entry_1_4_6.eulerParameterTerm q (-1) m *
        qBinomialSeries 0 q (q ^ (m + 1)) := by
  calc
    (∑' n : ℕ, doubleTerm q n m) =
        ∑' n : ℕ,
          Entry_1_4_6.eulerParameterTerm q (-1) m *
            qBinomialTerm 0 q (q ^ (m + 1)) n :=
      tsum_congr fun n => doubleTerm_eq_qBinomialColumnTerm q n m
    _ = Entry_1_4_6.eulerParameterTerm q (-1) m *
          qBinomialSeries 0 q (q ^ (m + 1)) := by
      rw [qBinomialSeries, tsum_mul_left]

/-- Multiplying a column by `(q;q)_infinity` cancels its finite prefix and
shifted tail, leaving the source-right partial-theta term. -/
theorem productColumn_eq_rightTerm (q : ℂ) (hq : chapterDomain q) (m : ℕ) :
    qPochhammerInfinity q q * (∑' n : ℕ, doubleTerm q n m) =
      rightTerm q m := by
  have harg : ‖q ^ (m + 1)‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg q) hq (by omega)
  have hseries :=
    qBinomialTheorem_crossMultiplied 0 q (q ^ (m + 1)) hq harg
  have hsplit := qPochhammerInfinity_eq_finite_mul_shift q q hq m
  have hfinite := finiteEulerPochhammer_ne_zero q hq m
  rw [show q * q ^ m = q ^ (m + 1) by rw [pow_succ']] at hsplit
  rw [column_eq, hsplit]
  unfold Entry_1_4_6.eulerParameterTerm rightTerm
  simp only [zero_mul] at hseries
  have hzero : qPochhammerInfinity 0 q = 1 := by
    simp [qPochhammerInfinity, qPochhammerFactor]
  rw [hzero] at hseries
  field_simp [hfinite]
  calc
    qPochhammerInfinity (q ^ (m + 1)) q *
          q ^ RNotesQseries.triangular m *
          qBinomialSeries 0 q (q ^ (m + 1)) =
        q ^ RNotesQseries.triangular m *
          (qPochhammerInfinity (q ^ (m + 1)) q *
            qBinomialSeries 0 q (q ^ (m + 1))) := by ring
    _ = q ^ RNotesQseries.triangular m := by rw [hseries]; ring

/-! ## Convergence and the source identity -/

/-- The source-left series is absolutely summable. -/
theorem leftSeries_summable (q : ℂ) (hq : chapterDomain q) :
    Summable (leftTerm q) := by
  have hrows := (doubleTerm_summable q hq).prod
  have hscaled :
      Summable (fun n : ℕ => qPochhammerInfinity q q * leftTerm q n) :=
    hrows.congr fun n => (leftProductTerm_eq_row q hq n).symm
  exact (summable_mul_left_iff (eulerPochhammerInfinity_ne_zero q hq)).mp hscaled

/-- The partial-theta series on the source right is absolutely summable. -/
theorem rightSeries_summable (q : ℂ) (hq : chapterDomain q) :
    Summable (rightTerm q) := by
  have hcolumns :
      Summable (fun m : ℕ => ∑' n : ℕ, doubleTerm q n m) := by
    simpa [Function.comp_def] using
      (doubleTerm_summable q hq).prod_symm.prod
  have hscaled := hcolumns.mul_left (qPochhammerInfinity q q)
  exact hscaled.congr fun m => productColumn_eq_rightTerm q hq m







end RNotes.PartII.Chapter01.Entry_1_4_10

end

section
set_option autoImplicit true
set_option relaxedAutoImplicit true

/-!
# Part II, Entry 1.4.11

Andrews--Berndt, Part II, printed page 19 (one-based chapter-PDF page 20),
formula (1.4.19), states

`sum n, q^(2*n) / (q;q)_n^2
  = (1 + 2 * sum n>=1, (-1)^n q^(n(n+1)/2)) / (q;q)_infinity^2`.

The book obtains the formula as a limiting specialization of the `h=1` Heine
transformation. The formal proof below deliberately records an elementary
alternative: finite-prefix factorization and Euler expansion produce an
absolutely summable double series. After the indices are interchanged, the
q-binomial theorem leaves two adjacent partial-theta terms. Their sum is the
false-theta numerator printed by the source. Thus the Lean theorem verifies
the printed identity, but does not certify the book's limiting derivation.
-/

namespace RNotes.PartII.Chapter01.Entry_1_4_11

open RNotes
open scoped Topology

/-! ## Source statement -/

/-- The chapter-wide convention `‖q‖ < 1`. -/
def chapterDomain (q : ℂ) : Prop :=
  ‖q‖ < 1

/-- The summand on the left side of Entry 1.4.11. -/
noncomputable def leftTerm (q : ℂ) (n : ℕ) : ℂ :=
  q ^ (2 * n) / (RNotes.Upstream.finiteQPoch q q n) ^ 2













/-! ## The common double series -/

/-- The Euler/q-binomial double-series kernel for the argument `q^2`. -/
noncomputable def doubleTerm (q : ℂ) (n m : ℕ) : ℂ :=
  qBinomialTerm 0 q (q ^ 2) n *
    Entry_1_4_6.eulerParameterTerm q (-1) m * q ^ (n * m)

/-- A row is an Euler parameter series for `(q^(n+1);q)_infinity`. -/
theorem doubleTerm_eq_eulerRowTerm (q : ℂ) (n m : ℕ) :
    doubleTerm q n m =
      qBinomialTerm 0 q (q ^ 2) n *
        Entry_1_4_6.eulerParameterTerm q (-(q ^ n)) m := by
  unfold doubleTerm Entry_1_4_6.eulerParameterTerm
  have hpower : (-(q ^ n)) ^ m = (-1 : ℂ) ^ m * q ^ (n * m) := by
    rw [show -(q ^ n) = (-1 : ℂ) * q ^ n by ring, mul_pow, ← pow_mul]
  rw [hpower]
  ring

/-- A column is a q-binomial series with argument `q^(m+2)`. -/
theorem doubleTerm_eq_qBinomialColumnTerm (q : ℂ) (n m : ℕ) :
    doubleTerm q n m =
      Entry_1_4_6.eulerParameterTerm q (-1) m *
        qBinomialTerm 0 q (q ^ (m + 2)) n := by
  have hpower : (q ^ (m + 2)) ^ n = (q ^ 2) ^ n * q ^ (n * m) := by
    rw [← pow_mul, ← pow_mul, ← pow_add]
    congr 1
    ring
  unfold doubleTerm qBinomialTerm qBinomialCoefficient
  rw [Entry_1_3_2.finiteQPoch_zero_parameter, hpower]
  ring

/-- The common double series is absolutely summable. -/
theorem doubleTerm_summable (q : ℂ) (hq : chapterDomain q) :
    Summable (Function.uncurry (doubleTerm q)) := by
  have hq2 : ‖q ^ 2‖ < 1 := Heine.norm_sq_lt_one q hq
  have hBinomial := qBinomialSeries_summable 0 q (q ^ 2) hq hq2
  have hEuler := Entry_1_4_8.eulerParameterSeries_summable q (-1) hq
  have hmajor :
      Summable (fun p : ℕ × ℕ =>
        ‖qBinomialTerm 0 q (q ^ 2) p.1‖ *
          ‖Entry_1_4_6.eulerParameterTerm q (-1) p.2‖) :=
    hBinomial.norm.mul_of_nonneg hEuler.norm
      (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)
  apply hmajor.of_norm_bounded
  rintro ⟨n, m⟩
  have hqpow : ‖q‖ ^ (n * m) ≤ 1 :=
    pow_le_one₀ (norm_nonneg q) hq.le
  rw [Function.uncurry_apply_pair, doubleTerm, norm_mul, norm_mul, norm_pow]
  calc
    ‖qBinomialTerm 0 q (q ^ 2) n‖ *
          ‖Entry_1_4_6.eulerParameterTerm q (-1) m‖ * ‖q‖ ^ (n * m) ≤
        (‖qBinomialTerm 0 q (q ^ 2) n‖ *
          ‖Entry_1_4_6.eulerParameterTerm q (-1) m‖) * 1 :=
      mul_le_mul_of_nonneg_left hqpow (by positivity)
    _ = ‖qBinomialTerm 0 q (q ^ 2) n‖ *
          ‖Entry_1_4_6.eulerParameterTerm q (-1) m‖ := by ring

/-! ## Row and column evaluations -/

/-- Euler's product formula evaluates each row. -/
theorem row_eq (q : ℂ) (hq : chapterDomain q) (n : ℕ) :
    (∑' m : ℕ, doubleTerm q n m) =
      qBinomialTerm 0 q (q ^ 2) n *
        qPochhammerInfinity (q ^ (n + 1)) q := by
  calc
    (∑' m : ℕ, doubleTerm q n m) =
        ∑' m : ℕ,
          qBinomialTerm 0 q (q ^ 2) n *
            Entry_1_4_6.eulerParameterTerm q (-(q ^ n)) m :=
      tsum_congr (doubleTerm_eq_eulerRowTerm q n)
    _ = qBinomialTerm 0 q (q ^ 2) n *
          Entry_1_4_6.eulerParameterSeries q (-(q ^ n)) := by
      rw [Entry_1_4_6.eulerParameterSeries, tsum_mul_left]
    _ = qBinomialTerm 0 q (q ^ 2) n *
          qPochhammerInfinity (-(-(q ^ n)) * q) q := by
      rw [Entry_1_4_6.eulerParameterSeries_eq_product q (-(q ^ n)) hq]
    _ = qBinomialTerm 0 q (q ^ 2) n *
          qPochhammerInfinity (q ^ (n + 1)) q := by
      rw [show -(-(q ^ n)) * q = q ^ (n + 1) by
        rw [neg_neg, pow_succ']
        ring]

/-- A row is one product-weighted source-left summand. -/
theorem leftProductTerm_eq_row (q : ℂ) (hq : chapterDomain q) (n : ℕ) :
    qPochhammerInfinity q q * leftTerm q n =
      ∑' m : ℕ, doubleTerm q n m := by
  have hsplit := qPochhammerInfinity_eq_finite_mul_shift q q hq n
  have hfinite := finiteEulerPochhammer_ne_zero q hq n
  rw [row_eq q hq n, hsplit]
  unfold leftTerm qBinomialTerm qBinomialCoefficient
  rw [Entry_1_3_2.finiteQPoch_zero_parameter,
    show q * q ^ n = q ^ (n + 1) by rw [pow_succ']]
  have hpow : (q ^ 2) ^ n = q ^ (2 * n) := by rw [← pow_mul]
  rw [hpow]
  field_simp [hfinite]

/-- The q-binomial theorem evaluates each column. -/
theorem column_eq (q : ℂ) (m : ℕ) :
    (∑' n : ℕ, doubleTerm q n m) =
      Entry_1_4_6.eulerParameterTerm q (-1) m *
        qBinomialSeries 0 q (q ^ (m + 2)) := by
  calc
    (∑' n : ℕ, doubleTerm q n m) =
        ∑' n : ℕ,
          Entry_1_4_6.eulerParameterTerm q (-1) m *
            qBinomialTerm 0 q (q ^ (m + 2)) n :=
      tsum_congr fun n => doubleTerm_eq_qBinomialColumnTerm q n m
    _ = Entry_1_4_6.eulerParameterTerm q (-1) m *
          qBinomialSeries 0 q (q ^ (m + 2)) := by
      rw [qBinomialSeries, tsum_mul_left]





/-! ## The false-theta numerator -/







/-! ## Convergence and the source identity -/

/-- The source-left series is absolutely summable. -/
theorem leftSeries_summable (q : ℂ) (hq : chapterDomain q) :
    Summable (leftTerm q) := by
  have hrows := (doubleTerm_summable q hq).prod
  have hscaled :
      Summable (fun n : ℕ => qPochhammerInfinity q q * leftTerm q n) :=
    hrows.congr fun n => (leftProductTerm_eq_row q hq n).symm
  exact (summable_mul_left_iff (eulerPochhammerInfinity_ne_zero q hq)).mp hscaled







end RNotes.PartII.Chapter01.Entry_1_4_11

end

section
set_option autoImplicit true
set_option relaxedAutoImplicit true

/-!
# Part II, Entry 1.4.12

Andrews--Berndt, Part II, Entry 1.4.12, formula (1.4.20), begins on printed
page 19 and is proved on printed page 20 (full-book PDF pages 30--31).  Under
the chapter convention `‖q‖ < 1`, it states that, for `‖a‖, ‖b‖ < 1` and a
positive integer `h`,

`(-b*q^h;q^h)_infinity *
    sum m, a^m*q^(m*(m+1)/2) / ((q;q)_m*(-b*q^h;q^h)_m)`

equals

`(-a*q;q)_infinity *
    sum m, b^m*q^(h*m*(m+1)/2) / ((q^h;q^h)_m*(-a*q;q)_(h*m))`.

The book obtains the identity from Theorem 1.2.1 by two limiting
specializations.  The formal proof below uses the elementary structure hidden
by those limits.  Split either outside product after the finite prefix in its
summand and expand the remaining tail with Euler's series.  Both sides become
the same absolutely summable double series, with its two indices interchanged.
Thus Lean verifies the printed identity by an explicitly recorded alternative
proof; it does not certify the book's limiting derivation.
-/

namespace RNotes.PartII.Chapter01.Entry_1_4_12

open RNotes
open scoped Topology

/-! ## Source statement -/

/-- The chapter condition together with the two bounds printed in the entry. -/
def sourceDomain (a b q : ℂ) : Prop :=
  ‖q‖ < 1 ∧ ‖a‖ < 1 ∧ ‖b‖ < 1

/-- The summand on the left side of Entry 1.4.12. -/
noncomputable def leftTerm (a b q : ℂ) (h m : ℕ) : ℂ :=
  a ^ m * q ^ RNotesQseries.triangular m /
    (RNotes.Upstream.finiteQPoch q q m *
      RNotes.Upstream.finiteQPoch (-b * q ^ h) (q ^ h) m)



/-- The summand on the right side of Entry 1.4.12. -/
noncomputable def rightTerm (a b q : ℂ) (h m : ℕ) : ℂ :=
  b ^ m * (q ^ h) ^ RNotesQseries.triangular m /
    (RNotes.Upstream.finiteQPoch (q ^ h) (q ^ h) m *
      RNotes.Upstream.finiteQPoch (-a * q) q (h * m))





/-! ## Domain consequences -/

/-- A positive power of the chapter base remains inside the open unit disk. -/
theorem poweredBase_norm_lt_one (a b q : ℂ) (h : ℕ)
    (hsource : sourceDomain a b q) (hh : 0 < h) :
    ‖q ^ h‖ < 1 := by
  rw [norm_pow]
  exact pow_lt_one₀ (norm_nonneg q) hsource.1 (Nat.ne_of_gt hh)

/-- The finite parameter on the left lies inside the open unit disk. -/
theorem leftParameter_norm_lt_one (a b q : ℂ) (h : ℕ)
    (hsource : sourceDomain a b q) (hh : 0 < h) :
    ‖-b * q ^ h‖ < 1 := by
  rw [norm_mul, norm_neg]
  have hQ := poweredBase_norm_lt_one a b q h hsource hh
  calc
    ‖b‖ * ‖q ^ h‖ ≤ ‖b‖ * 1 :=
      mul_le_mul_of_nonneg_left hQ.le (norm_nonneg b)
    _ = ‖b‖ := by ring
    _ < 1 := hsource.2.2

/-- The finite parameter on the right lies inside the open unit disk. -/
theorem rightParameter_norm_lt_one (a b q : ℂ)
    (hsource : sourceDomain a b q) :
    ‖-a * q‖ < 1 := by
  rw [norm_mul, norm_neg]
  calc
    ‖a‖ * ‖q‖ ≤ ‖a‖ * 1 :=
      mul_le_mul_of_nonneg_left hsource.1.le (norm_nonneg a)
    _ = ‖a‖ := by ring
    _ < 1 := hsource.2.1

/-- Every finite q-Pochhammer denominator in the printed identity is
nonzero on the source domain. -/
theorem sourceDenominators (a b q : ℂ) (h : ℕ)
    (hsource : sourceDomain a b q) (hh : 0 < h) :
    (∀ m : ℕ,
      RNotes.Upstream.finiteQPoch q q m ≠ 0) ∧
    (∀ m : ℕ,
      RNotes.Upstream.finiteQPoch (-b * q ^ h) (q ^ h) m ≠ 0) ∧
    (∀ m : ℕ,
      RNotes.Upstream.finiteQPoch (q ^ h) (q ^ h) m ≠ 0) ∧
    (∀ m : ℕ,
      RNotes.Upstream.finiteQPoch (-a * q) q m ≠ 0) := by
  have hQ := poweredBase_norm_lt_one a b q h hsource hh
  exact ⟨finiteEulerPochhammer_ne_zero q hsource.1,
    Entry_1_4_6.denominatorAdmissible_of_norm_lt_one
      (-b * q ^ h) (q ^ h)
      (leftParameter_norm_lt_one a b q h hsource hh) hQ,
    finiteEulerPochhammer_ne_zero (q ^ h) hQ,
    Entry_1_4_6.denominatorAdmissible_of_norm_lt_one
      (-a * q) q (rightParameter_norm_lt_one a b q hsource) hsource.1⟩

/-! ## The common double series -/

/-- The common kernel exposed by expanding either shifted product tail. -/
noncomputable def doubleTerm (a b q : ℂ) (h r s : ℕ) : ℂ :=
  Entry_1_4_6.eulerParameterTerm q a r *
    Entry_1_4_6.eulerParameterTerm (q ^ h) b s *
      (q ^ h) ^ (r * s)

/-- A row is Euler's series with parameter `b*(q^h)^r`. -/
theorem doubleTerm_eq_rowTerm (a b q : ℂ) (h r s : ℕ) :
    doubleTerm a b q h r s =
      Entry_1_4_6.eulerParameterTerm q a r *
        Entry_1_4_6.eulerParameterTerm
          (q ^ h) (b * (q ^ h) ^ r) s := by
  unfold doubleTerm Entry_1_4_6.eulerParameterTerm
  rw [mul_pow, ← pow_mul]
  ring

/-- A column is Euler's series with parameter `a*(q^h)^s`. -/
theorem doubleTerm_eq_columnTerm (a b q : ℂ) (h r s : ℕ) :
    doubleTerm a b q h r s =
      Entry_1_4_6.eulerParameterTerm (q ^ h) b s *
        Entry_1_4_6.eulerParameterTerm q (a * (q ^ h) ^ s) r := by
  unfold doubleTerm Entry_1_4_6.eulerParameterTerm
  rw [mul_pow, ← pow_mul]
  ring

/-- The common double series is absolutely summable. -/
theorem doubleTerm_summable (a b q : ℂ) (h : ℕ)
    (hsource : sourceDomain a b q) (hh : 0 < h) :
    Summable (Function.uncurry (doubleTerm a b q h)) := by
  have hQ := poweredBase_norm_lt_one a b q h hsource hh
  have hA := Entry_1_4_8.eulerParameterSeries_summable q a hsource.1
  have hB :=
    Entry_1_4_8.eulerParameterSeries_summable (q ^ h) b hQ
  have hmajor :
      Summable (fun p : ℕ × ℕ =>
        ‖Entry_1_4_6.eulerParameterTerm q a p.1‖ *
          ‖Entry_1_4_6.eulerParameterTerm (q ^ h) b p.2‖) :=
    hA.norm.mul_of_nonneg hB.norm
      (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)
  apply hmajor.of_norm_bounded
  rintro ⟨r, s⟩
  have hcross : ‖q ^ h‖ ^ (r * s) ≤ 1 :=
    pow_le_one₀ (norm_nonneg (q ^ h)) hQ.le
  rw [Function.uncurry_apply_pair, doubleTerm, norm_mul, norm_mul, norm_pow]
  calc
    ‖Entry_1_4_6.eulerParameterTerm q a r‖ *
          ‖Entry_1_4_6.eulerParameterTerm (q ^ h) b s‖ *
          ‖q ^ h‖ ^ (r * s) ≤
        (‖Entry_1_4_6.eulerParameterTerm q a r‖ *
          ‖Entry_1_4_6.eulerParameterTerm (q ^ h) b s‖) * 1 :=
      mul_le_mul_of_nonneg_left hcross (by positivity)
    _ = ‖Entry_1_4_6.eulerParameterTerm q a r‖ *
          ‖Entry_1_4_6.eulerParameterTerm (q ^ h) b s‖ := by ring

/-! ## Row and column evaluations -/

/-- Euler's product formula evaluates a row. -/
theorem row_eq (a b q : ℂ) (h r : ℕ)
    (hsource : sourceDomain a b q) (hh : 0 < h) :
    (∑' s : ℕ, doubleTerm a b q h r s) =
      Entry_1_4_6.eulerParameterTerm q a r *
        qPochhammerInfinity (-(b * (q ^ h) ^ r) * (q ^ h)) (q ^ h) := by
  have hQ := poweredBase_norm_lt_one a b q h hsource hh
  calc
    (∑' s : ℕ, doubleTerm a b q h r s) =
        ∑' s : ℕ,
          Entry_1_4_6.eulerParameterTerm q a r *
            Entry_1_4_6.eulerParameterTerm
              (q ^ h) (b * (q ^ h) ^ r) s :=
      tsum_congr (doubleTerm_eq_rowTerm a b q h r)
    _ = Entry_1_4_6.eulerParameterTerm q a r *
          Entry_1_4_6.eulerParameterSeries
            (q ^ h) (b * (q ^ h) ^ r) := by
      rw [Entry_1_4_6.eulerParameterSeries, tsum_mul_left]
    _ = Entry_1_4_6.eulerParameterTerm q a r *
          qPochhammerInfinity (-(b * (q ^ h) ^ r) * (q ^ h)) (q ^ h) := by
      rw [Entry_1_4_6.eulerParameterSeries_eq_product
        (q ^ h) (b * (q ^ h) ^ r) hQ]

/-- The outside product times one left summand is one row. -/
theorem leftProductTerm_eq_row (a b q : ℂ) (h r : ℕ)
    (hsource : sourceDomain a b q) (hh : 0 < h) :
    qPochhammerInfinity (-b * q ^ h) (q ^ h) *
        leftTerm a b q h r =
      ∑' s : ℕ, doubleTerm a b q h r s := by
  have hQ := poweredBase_norm_lt_one a b q h hsource hh
  have hsplit :=
    qPochhammerInfinity_eq_finite_mul_shift
      (-b * q ^ h) (q ^ h) hQ r
  have hshift :
      (-b * q ^ h) * (q ^ h) ^ r =
        -(b * (q ^ h) ^ r) * (q ^ h) := by ring
  rw [hshift] at hsplit
  have hdens := sourceDenominators a b q h hsource hh
  have hleftDen :
      RNotes.Upstream.finiteQPoch (-(b * q ^ h)) (q ^ h) r ≠ 0 := by
    simpa [neg_mul] using hdens.2.1 r
  rw [row_eq a b q h r hsource hh, hsplit]
  unfold leftTerm Entry_1_4_6.eulerParameterTerm
  field_simp [hdens.1 r, hleftDen]

/-- Euler's product formula evaluates a column. -/
theorem column_eq (a b q : ℂ) (h s : ℕ)
    (hsource : sourceDomain a b q) :
    (∑' r : ℕ, doubleTerm a b q h r s) =
      Entry_1_4_6.eulerParameterTerm (q ^ h) b s *
        qPochhammerInfinity (-(a * (q ^ h) ^ s) * q) q := by
  calc
    (∑' r : ℕ, doubleTerm a b q h r s) =
        ∑' r : ℕ,
          Entry_1_4_6.eulerParameterTerm (q ^ h) b s *
            Entry_1_4_6.eulerParameterTerm q (a * (q ^ h) ^ s) r :=
      tsum_congr fun r => doubleTerm_eq_columnTerm a b q h r s
    _ = Entry_1_4_6.eulerParameterTerm (q ^ h) b s *
          Entry_1_4_6.eulerParameterSeries q (a * (q ^ h) ^ s) := by
      rw [Entry_1_4_6.eulerParameterSeries, tsum_mul_left]
    _ = Entry_1_4_6.eulerParameterTerm (q ^ h) b s *
          qPochhammerInfinity (-(a * (q ^ h) ^ s) * q) q := by
      rw [Entry_1_4_6.eulerParameterSeries_eq_product
        q (a * (q ^ h) ^ s) hsource.1]

/-- The outside product times one right summand is one column. -/
theorem rightProductTerm_eq_column (a b q : ℂ) (h s : ℕ)
    (hsource : sourceDomain a b q) (hh : 0 < h) :
    qPochhammerInfinity (-a * q) q * rightTerm a b q h s =
      ∑' r : ℕ, doubleTerm a b q h r s := by
  have hsplit :=
    qPochhammerInfinity_eq_finite_mul_shift (-a * q) q hsource.1 (h * s)
  have hpower : (q ^ h) ^ s = q ^ (h * s) := by rw [← pow_mul]
  have hshift :
      (-a * q) * q ^ (h * s) = -(a * (q ^ h) ^ s) * q := by
    rw [hpower]
    ring
  rw [hshift] at hsplit
  have hdens := sourceDenominators a b q h hsource hh
  have hrightDen :
      RNotes.Upstream.finiteQPoch (-(a * q)) q (h * s) ≠ 0 := by
    simpa [neg_mul] using hdens.2.2.2 (h * s)
  rw [column_eq a b q h s hsource, hsplit]
  unfold rightTerm Entry_1_4_6.eulerParameterTerm
  field_simp [hdens.2.2.1 s, hrightDen]

/-! ## Convergence and the source identity -/

/-- The printed left series is absolutely summable. -/
theorem leftSeries_summable (a b q : ℂ) (h : ℕ)
    (hsource : sourceDomain a b q) (hh : 0 < h) :
    Summable (leftTerm a b q h) := by
  have hrows := (doubleTerm_summable a b q h hsource hh).prod
  have hscaled :
      Summable (fun r : ℕ =>
        qPochhammerInfinity (-b * q ^ h) (q ^ h) *
          leftTerm a b q h r) :=
    hrows.congr fun r => (leftProductTerm_eq_row a b q h r hsource hh).symm
  have hproduct : qPochhammerInfinity (-b * q ^ h) (q ^ h) ≠ 0 :=
    qPochhammerInfinity_ne_zero_of_norm_lt_one
      (-b * q ^ h) (q ^ h)
      (leftParameter_norm_lt_one a b q h hsource hh)
      (poweredBase_norm_lt_one a b q h hsource hh)
  exact (summable_mul_left_iff hproduct).mp hscaled

/-- The printed right series is absolutely summable. -/
theorem rightSeries_summable (a b q : ℂ) (h : ℕ)
    (hsource : sourceDomain a b q) (hh : 0 < h) :
    Summable (rightTerm a b q h) := by
  have hcolumns :=
    (doubleTerm_summable a b q h hsource hh).prod_symm.prod
  have hscaled :
      Summable (fun s : ℕ =>
        qPochhammerInfinity (-a * q) q * rightTerm a b q h s) :=
    hcolumns.congr fun s =>
      (rightProductTerm_eq_column a b q h s hsource hh).symm
  have hproduct : qPochhammerInfinity (-a * q) q ≠ 0 :=
    qPochhammerInfinity_ne_zero_of_norm_lt_one
      (-a * q) q (rightParameter_norm_lt_one a b q hsource) hsource.1
  exact (summable_mul_left_iff hproduct).mp hscaled





end RNotes.PartII.Chapter01.Entry_1_4_12

end

section
set_option autoImplicit true
set_option relaxedAutoImplicit true

/-!
# Part II, Entry 1.4.13

Andrews--Berndt, Part II, Entry 1.4.13, formula following (1.4.20), printed
page 20 (full-book PDF page 31), states a parity decomposition obtained from
Theorem 1.2.2. The source assumes |a| < 1, in addition to the chapter
convention |q| < 1, but places no restriction on b.

In the source's notation the displayed formula is

    sum m>=0, (a*q)^m / ((q^2;q^2)_m*(b*q;q)_m)
      = 1 / ((a*q;q^2)_infinity*(b*q;q)_infinity)
          * sum m>=0, (a*q;q^2)_m*b^(2*m)*q^(2*m^2+m)/(q;q)_(2*m)
        - 1 / ((a*q^2;q^2)_infinity*(b*q;q)_infinity)
          * sum m>=0, (a*q^2;q^2)_m*b^(2*m+1)
              *q^(2*m^2+3*m+1)/(q;q)_(2*m+1).

That printed domain is defective: (b*q;q)_m occurs in a denominator and can
vanish, for example at q=1/2 and b=2. We therefore distinguish the literal
quotient formula on the explicit regular locus, a denominator-free
continuation, and a product-multiplied theorem for the continuation.

The corrected theorem is proved without the singular parameter limit used in
the book. Euler expansion turns the continued left side into an absolutely
summable double series. A q-binomial column evaluation followed by an
even/odd split gives exactly the two printed right branches.
-/

namespace RNotes.PartII.Chapter01.Entry_1_4_13

open RNotes
open scoped Topology

/-! ## Source and corrected formulations -/

/-- The analytic domain actually printed for Entry 1.4.13: the chapter-wide
condition `‖q‖ < 1` together with the entry's condition `‖a‖ < 1`.  The
absence of any condition on `b` is intentional here, because this definition
records the source domain before repairing its finite-denominator defect. -/
def sourceDomain (a q : ℂ) : Prop :=
  ‖q‖ < 1 ∧ ‖a‖ < 1

























/-! ## Source-domain audit -/



/-! ## Analytic consequences of the corrected domain -/

/-- The geometric q-binomial argument lies inside the open unit disk. -/
theorem norm_aq_lt_one (a q : ℂ) (hsource : sourceDomain a q) :
    ‖a * q‖ < 1 := by
  rw [norm_mul]
  calc
    ‖a‖ * ‖q‖ ≤ ‖a‖ * 1 :=
      mul_le_mul_of_nonneg_left hsource.1.le (norm_nonneg a)
    _ = ‖a‖ := by ring
    _ < 1 := hsource.2





/-! ## The common double series -/

/-- The common double-series kernel.  The first factor is the q-binomial
coefficient row in base `q^2`; the second is Euler's coefficient in base `q`;
the coupling `q^(n*m)` is what lets rows reconstruct shifted product tails
and columns reconstruct the two parity branches. -/
noncomputable def doubleTerm (a b q : ℂ) (n m : ℕ) : ℂ :=
  qBinomialTerm 0 (q ^ 2) (a * q) n *
    Entry_1_4_6.eulerParameterTerm q (-b) m * q ^ (n * m)

/-- A row is Euler's series with parameter (-b)*q^n. -/
theorem doubleTerm_eq_rowTerm (a b q : ℂ) (n m : ℕ) :
    doubleTerm a b q n m =
      qBinomialTerm 0 (q ^ 2) (a * q) n *
        Entry_1_4_6.eulerParameterTerm q ((-b) * q ^ n) m := by
  unfold doubleTerm Entry_1_4_6.eulerParameterTerm
  rw [mul_pow, ← pow_mul]
  ring

/-- A column is a q-binomial series with argument (a*q)*q^m. -/
theorem doubleTerm_eq_columnTerm (a b q : ℂ) (n m : ℕ) :
    doubleTerm a b q n m =
      Entry_1_4_6.eulerParameterTerm q (-b) m *
        qBinomialTerm 0 (q ^ 2) ((a * q) * q ^ m) n := by
  unfold doubleTerm qBinomialTerm
  rw [mul_pow]
  ring

/-- The common double series is absolutely summable on the printed
`a,q`-domain, with no restriction on `b`.  Separate q-binomial and Euler
majorants dominate the kernel because `‖q‖^(n*m) <= 1`; this is the Fubini
certificate used to interchange its indices. -/
theorem doubleTerm_summable (a b q : ℂ)
    (hsource : sourceDomain a q) :
    Summable (Function.uncurry (doubleTerm a b q)) := by
  have hq2 := Heine.norm_sq_lt_one q hsource.1
  have hBinomial :=
    qBinomialSeries_summable 0 (q ^ 2) (a * q)
      hq2 (norm_aq_lt_one a q hsource)
  have hEuler :=
    Entry_1_4_8.eulerParameterSeries_summable q (-b) hsource.1
  have hmajor :
      Summable (fun p : ℕ × ℕ =>
        ‖qBinomialTerm 0 (q ^ 2) (a * q) p.1‖ *
          ‖Entry_1_4_6.eulerParameterTerm q (-b) p.2‖) :=
    hBinomial.norm.mul_of_nonneg hEuler.norm
      (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)
  apply hmajor.of_norm_bounded
  rintro ⟨n, m⟩
  have hcross : ‖q‖ ^ (n * m) ≤ 1 :=
    pow_le_one₀ (norm_nonneg q) hsource.1.le
  rw [Function.uncurry_apply_pair, doubleTerm, norm_mul, norm_mul, norm_pow]
  calc
    ‖qBinomialTerm 0 (q ^ 2) (a * q) n‖ *
          ‖Entry_1_4_6.eulerParameterTerm q (-b) m‖ *
          ‖q‖ ^ (n * m) ≤
        (‖qBinomialTerm 0 (q ^ 2) (a * q) n‖ *
          ‖Entry_1_4_6.eulerParameterTerm q (-b) m‖) * 1 :=
      mul_le_mul_of_nonneg_left hcross (by positivity)
    _ = ‖qBinomialTerm 0 (q ^ 2) (a * q) n‖ *
          ‖Entry_1_4_6.eulerParameterTerm q (-b) m‖ := by ring

/-! ## Row evaluation -/

/-- Euler's product formula evaluates each row. -/
theorem row_eq (a b q : ℂ) (n : ℕ)
    (hsource : sourceDomain a q) :
    (∑' m : ℕ, doubleTerm a b q n m) =
      qBinomialTerm 0 (q ^ 2) (a * q) n *
        qPochhammerInfinity (b * q ^ (n + 1)) q := by
  calc
    (∑' m : ℕ, doubleTerm a b q n m) =
        ∑' m : ℕ,
          qBinomialTerm 0 (q ^ 2) (a * q) n *
            Entry_1_4_6.eulerParameterTerm q ((-b) * q ^ n) m :=
      tsum_congr (doubleTerm_eq_rowTerm a b q n)
    _ = qBinomialTerm 0 (q ^ 2) (a * q) n *
          Entry_1_4_6.eulerParameterSeries q ((-b) * q ^ n) := by
      rw [Entry_1_4_6.eulerParameterSeries, tsum_mul_left]
    _ = qBinomialTerm 0 (q ^ 2) (a * q) n *
          qPochhammerInfinity (-((-b) * q ^ n) * q) q := by
      rw [Entry_1_4_6.eulerParameterSeries_eq_product
        q ((-b) * q ^ n) hsource.1]
    _ = qBinomialTerm 0 (q ^ 2) (a * q) n *
          qPochhammerInfinity (b * q ^ (n + 1)) q := by
      rw [show -((-b) * q ^ n) * q = b * q ^ (n + 1) by
        rw [pow_succ']
        ring]



/-! ## Column evaluation and parity -/



/-- The q-binomial theorem evaluates each column. -/
theorem column_eq (a b q : ℂ) (m : ℕ) :
    (∑' n : ℕ, doubleTerm a b q n m) =
      Entry_1_4_6.eulerParameterTerm q (-b) m *
        qBinomialSeries 0 (q ^ 2) ((a * q) * q ^ m) := by
  calc
    (∑' n : ℕ, doubleTerm a b q n m) =
        ∑' n : ℕ,
          Entry_1_4_6.eulerParameterTerm q (-b) m *
            qBinomialTerm 0 (q ^ 2) ((a * q) * q ^ m) n :=
      tsum_congr fun n => doubleTerm_eq_columnTerm a b q n m
    _ = Entry_1_4_6.eulerParameterTerm q (-b) m *
          qBinomialSeries 0 (q ^ 2) ((a * q) * q ^ m) := by
      rw [qBinomialSeries, tsum_mul_left]













/-! ## Corrected identity -/





/-! ## Recovery of the literal source statement -/









end RNotes.PartII.Chapter01.Entry_1_4_13

end

section
set_option autoImplicit true
set_option relaxedAutoImplicit true

/-!
# Part II, Entry 1.4.14

Andrews--Berndt, Part II, Entry 1.4.14, printed page 20 (one-based chapter
PDF page 16), records Padmavathamma's parity identity

    (q²;q⁴)∞ ∑ n≥0 (a*q²;q²)_n q^(n(n+1)/2)/(q;q)_n
      = (a*q⁴;q⁴)∞ ∑ n≥0 (a*q²;q⁴)_n q^(4n²)/(q²;q²)_(2n)
        + (a*q²;q⁴)∞ ∑ n≥0 (a*q⁴;q⁴)_n
              q^(4n²+4n+1)/(q²;q²)_(2n+1).

The chapter convention is `‖q‖ < 1`, and the entry allows every complex
`a`.  The source first substitutes `q → q²` and `b = -1/q` in Entry
1.4.13, then invokes its auxiliary equation (1.4.21), obtained from the Heine
transformation.  We preserve that architecture.  Equation (1.4.21) is proved
directly from one absolutely summable double series; the local parity identity
is the exact specialization of the already formalized Entry 1.4.13.  These
give the formula for `‖a‖ < 1`, and normal convergence plus the complex identity
theorem extends it to arbitrary `a`.  Thus the formal proof validates the
source's two displayed reductions while replacing the terse Heine limit by an
elementary q-binomial/Euler double-series argument.
-/

namespace RNotes.PartII.Chapter01.Entry_1_4_14

open RNotes
open Filter
open scoped Topology

/-! ## Source statement and the auxiliary equation (1.4.21) -/

/-- The standing Chapter 1 condition on the base. -/
def chapterDomain (q : ℂ) : Prop :=
  ‖q‖ < 1



/-- The `n`th summand on the left of Entry 1.4.14.  Its triangular q-power
dominates the polynomial growth of `(a*q²;q²)_n`, so the resulting series is
entire in `a`. -/
noncomputable def leftTerm (a q : ℂ) (n : ℕ) : ℂ :=
  RNotes.Upstream.finiteQPoch (a * q ^ 2) (q ^ 2) n *
      q ^ RNotesQseries.triangular n /
    RNotes.Upstream.finiteQPoch q q n

/-- The source-left series before its outside factor `(q²;q⁴)∞`. -/
noncomputable def leftSeries (a q : ℂ) : ℂ :=
  ∑' n : ℕ, leftTerm a q n

















/-! ## Elementary finite- and infinite-product algebra -/

/-- Squaring the chapter base preserves the open-unit-disk condition. -/
theorem norm_q_sq_lt_one (q : ℂ) (hq : chapterDomain q) :
    ‖q ^ 2‖ < 1 :=
  Heine.norm_sq_lt_one q hq









/-! ## A direct proof of the source's equation (1.4.21) -/











/-! ### Row evaluation -/





/-! ### Column evaluation -/







/-! ### Assembly of equation (1.4.21) -/





/-! ## The specialized parity identity from Entry 1.4.13 -/





















/-! ## Local source identity -/



/-! ## The zero-base endpoint -/

/-- Every positive-index left summand vanishes at `q=0`. -/
theorem leftTerm_q_zero_succ (a : ℂ) (n : ℕ) :
    leftTerm a 0 (n + 1) = 0 := by
  have hpos : RNotesQseries.triangular (n + 1) ≠ 0 := by
    rw [RNotesQseries.triangular_succ]
    omega
  simp [leftTerm, hpos]





/-- The left series has value one at zero base. -/
@[simp] theorem leftSeries_q_zero (a : ℂ) :
    leftSeries a 0 = 1 := by
  rw [leftSeries, tsum_eq_single 0]
  · simp [leftTerm]
  · intro n hn
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
    exact leftTerm_q_zero_succ a n







/-! ## Entire dependence on the parameter -/





















/-! ## Analytic continuation -/



















end RNotes.PartII.Chapter01.Entry_1_4_14

end

section
set_option autoImplicit true
set_option relaxedAutoImplicit true

/-!
# Part II, Entry 1.4.15

Andrews--Berndt, Part II, Entry 1.4.15, printed pages 20--21 (one-based
chapter PDF pages 16--17), records Padmavathamma's companion parity identity

    (q²;q⁴)∞ ∑ n≥0 (a*q²;q²)_n q^((n+1)(n+2)/2)/(q;q)_n
      = (a*q⁴;q⁴)∞ ∑ n≥0 (a*q²;q⁴)_n
            q^(4n²+4n+1)/(q²;q²)_(2n)
        + (a*q²;q⁴)∞ ∑ n≥0 (a*q⁴;q⁴)_n
            q^(4n²+8n+4)/(q²;q²)_(2n+1).

The chapter convention is `‖q‖ < 1`, and `a` is arbitrary.  The printed
proof substitutes `q → q²` and `b = -q` in Entry 1.4.13, multiplies by
`q/(1+q)`, and invokes equation (1.4.22), a specialization of the Heine
transformation.  We preserve this architecture.  Equation (1.4.22) is proved
by an absolutely summable double series closely related to the one used for
Entry 1.4.14.  The source calculation gives the identity for `‖a‖ < 1`;
normal convergence and the complex identity theorem then cover every complex
`a`.
-/

namespace RNotes.PartII.Chapter01.Entry_1_4_15

open RNotes
open Filter
open scoped Topology

/-! ## Source statement and auxiliary equation (1.4.22) -/

/-- The standing Chapter 1 condition on the base. -/
def chapterDomain (q : ℂ) : Prop :=
  ‖q‖ < 1























/-! ## Product algebra -/

/-- Squaring the chapter base preserves the open-unit-disk condition. -/
theorem norm_q_sq_lt_one (q : ℂ) (hq : chapterDomain q) :
    ‖q ^ 2‖ < 1 :=
  Entry_1_4_14.norm_q_sq_lt_one q hq









/-! ## A direct proof of equation (1.4.22) -/











/-! ### Row evaluation -/





/-! ### Column evaluation -/







/-! ### Assembly of equation (1.4.22) -/





/-! ## Specialization of Entry 1.4.13 -/





























/-! ## Local source identity -/



/-! ## Entire dependence on the parameter -/

















/-! ## Analytic continuation -/















end RNotes.PartII.Chapter01.Entry_1_4_15

end

section
set_option autoImplicit true
set_option relaxedAutoImplicit true

/-!
# Part II, Entry 1.4.16

Andrews--Berndt, Part II, Entry 1.4.16, printed page 21 (one-based chapter
PDF page 17), records the parity identity

    (q;q²)∞ ∑ n≥0 (-1)^n (a*q;q)_(2n) q^(n(n+1))/(q²;q²)_n
      = (a*q²;q²)∞ ∑ n≥0 (a*q;q²)_n
            q^(2n²+n)/(q;q)_(2n)
        - (a*q;q²)∞ ∑ n≥0 (a*q²;q²)_n
            q^(2n²+3n+1)/(q;q)_(2n+1).

The chapter convention is `‖q‖ < 1`, and `a` is arbitrary.  The source
sets `b=1` in Entry 1.4.13 and reduces the result to equation (1.4.23),
obtained there as a limit of the q-Gauss summation.  We prove (1.4.23)
directly by an absolutely summable double series.  Row evaluation uses
Euler's product series with base `q²`; column evaluation uses the q-binomial
theorem with base `q`.  This gives the source identity first for `‖a‖ < 1`.
Normal convergence and the complex identity theorem then remove that
temporary bound.
-/

namespace RNotes.PartII.Chapter01.Entry_1_4_16

open RNotes
open Filter
open scoped Topology

/-! ## Source statement and auxiliary equation (1.4.23) -/

/-- The standing Chapter 1 condition on the base. -/
def chapterDomain (q : ℂ) : Prop :=
  ‖q‖ < 1

/-- The local parameter disk on which Entry 1.4.13 applies directly. -/
def localDomain (a q : ℂ) : Prop :=
  chapterDomain q ∧ ‖a‖ < 1





















/-! ## Product algebra and convergence data -/

/-- Squaring the chapter base preserves the open-unit-disk condition. -/
theorem norm_q_sq_lt_one (q : ℂ) (hq : chapterDomain q) :
    ‖q ^ 2‖ < 1 :=
  Entry_1_4_14.norm_q_sq_lt_one q hq

/-- The local hypotheses put `a*q` inside the q-binomial disk. -/
theorem norm_aq_lt_one (a q : ℂ) (hlocal : localDomain a q) :
    ‖a * q‖ < 1 := by
  rw [norm_mul]
  exact mul_lt_one_of_nonneg_of_lt_one_left
    (norm_nonneg a) hlocal.2 hlocal.1.le





/-! ## A direct double-series proof of equation (1.4.23) -/









/-! ### Row evaluation -/





/-! ### Column evaluation -/







/-! ### Assembly of equation (1.4.23) -/





/-! ## Specialization of Entry 1.4.13 -/











/-! ## Local source identity -/



/-! ## Entire dependence on the parameter -/

/-!
The left series contains `(a*q;q)_(2n)`, whereas the reusable engine from
Entry 1.4.14 uses a product of length `n`.  The following small extension
records the same normal-convergence argument for the even truncation length.
Its hypotheses are deliberately expressed in terms of the fixed weights, so
later entries with `(z*c;Q)_(2n)` can reuse it unchanged.
-/











/-! ### Normal convergence of the three source series -/



















/-! ## Analytic continuation -/



















end RNotes.PartII.Chapter01.Entry_1_4_16

end

section
set_option autoImplicit true
set_option relaxedAutoImplicit true

/-!
# Part II, Entry 1.4.17

Andrews--Berndt, Part II, Entry 1.4.17, printed page 22 (one-based chapter
PDF page 18), states that for each positive integer `h`,

    (-a*q;q)∞ ∑ m≥0 b^m q^(m(m+1)/2)
      / ((q;q)_m (-a*q;q)_(h*m))

is symmetric in `a` and `b`.  The source cancels the finite denominator
against the outside product, expands the remaining tail by the q-binomial
theorem, and obtains the manifestly symmetric double series

    ∑ m,j≥0 b^m a^j q^(triangular m + triangular j + h*m*j)
      / ((q;q)_m (q;q)_j).

There is a genuine domain omission in the printed statement: for arbitrary
`a`, the finite product `(-a*q;q)_(h*m)` can vanish.  We therefore separate
the literal expression on its regular locus from the denominator-free
continuation obtained by cancelling each finite prefix.  The continuation is
symmetric for all complex `a,b`; on the regular locus it agrees exactly with
the printed expression.
-/

namespace RNotes.PartII.Chapter01.Entry_1_4_17

open RNotes

/-! ## Literal and continued formulations -/



















/-! ## Source-domain audit -/



/-! ## The symmetric double series -/

/-- The common double-series kernel in the source proof. -/
noncomputable def doubleTerm (a b q : ℂ) (h m j : ℕ) : ℂ :=
  Entry_1_4_6.eulerParameterTerm q b m *
    Entry_1_4_6.eulerParameterTerm q a j * q ^ (h * m * j)

/-- Moving the cross power into Euler's parameter identifies a row. -/
theorem doubleTerm_eq_rowTerm (a b q : ℂ) (h m j : ℕ) :
    doubleTerm a b q h m j =
      Entry_1_4_6.eulerParameterTerm q b m *
        Entry_1_4_6.eulerParameterTerm q (a * q ^ (h * m)) j := by
  unfold doubleTerm Entry_1_4_6.eulerParameterTerm
  rw [mul_pow, ← pow_mul]
  ring



/-- Quadratic Euler decay makes the double series absolutely summable for
arbitrary complex `a,b`. -/
theorem doubleTerm_summable (a b q : ℂ) (h : ℕ)
    (hq : ‖q‖ < 1) :
    Summable (Function.uncurry (doubleTerm a b q h)) := by
  have hb := Entry_1_4_8.eulerParameterSeries_summable q b hq
  have ha := Entry_1_4_8.eulerParameterSeries_summable q a hq
  have hmajor : Summable (fun p : ℕ × ℕ =>
      ‖Entry_1_4_6.eulerParameterTerm q b p.1‖ *
        ‖Entry_1_4_6.eulerParameterTerm q a p.2‖) :=
    hb.norm.mul_of_nonneg ha.norm
      (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)
  apply hmajor.of_norm_bounded
  rintro ⟨m, j⟩
  have hcross : ‖q‖ ^ (h * m * j) ≤ 1 :=
    pow_le_one₀ (norm_nonneg q) hq.le
  rw [Function.uncurry_apply_pair, doubleTerm,
    norm_mul, norm_mul, norm_pow]
  simpa using
    (mul_le_mul_of_nonneg_left hcross
      (mul_nonneg
        (norm_nonneg (Entry_1_4_6.eulerParameterTerm q b m))
        (norm_nonneg (Entry_1_4_6.eulerParameterTerm q a j))))

/-! ## Row evaluation and the removable continuation -/

/-- Euler's product formula evaluates the `m`th row as the shifted product
tail occurring in `continuedTerm`. -/
theorem row_eq (a b q : ℂ) (h m : ℕ) (hq : ‖q‖ < 1) :
    (∑' j : ℕ, doubleTerm a b q h m j) =
      Entry_1_4_6.eulerParameterTerm q b m *
        qPochhammerInfinity (-a * q ^ (h * m + 1)) q := by
  calc
    (∑' j : ℕ, doubleTerm a b q h m j) =
        ∑' j : ℕ,
          Entry_1_4_6.eulerParameterTerm q b m *
            Entry_1_4_6.eulerParameterTerm q (a * q ^ (h * m)) j :=
      tsum_congr (doubleTerm_eq_rowTerm a b q h m)
    _ = Entry_1_4_6.eulerParameterTerm q b m *
          Entry_1_4_6.eulerParameterSeries q (a * q ^ (h * m)) := by
      rw [Entry_1_4_6.eulerParameterSeries, tsum_mul_left]
    _ = Entry_1_4_6.eulerParameterTerm q b m *
          qPochhammerInfinity (-(a * q ^ (h * m)) * q) q := by
      rw [Entry_1_4_6.eulerParameterSeries_eq_product
        q (a * q ^ (h * m)) hq]
    _ = Entry_1_4_6.eulerParameterTerm q b m *
          qPochhammerInfinity (-a * q ^ (h * m + 1)) q := by
      congr 2
      rw [pow_succ]
      ring







/-! ## Recovery of the literal source expression -/







end RNotes.PartII.Chapter01.Entry_1_4_17

end

section
set_option autoImplicit true
set_option relaxedAutoImplicit true

/-!
# Part II, Entry 1.4.18 (corrected in the source)

Andrews--Berndt, Part II, Entry 1.4.18, printed page 22 (one-based chapter
PDF page 18), repairs a crossed-out and incomplete notebook formula.  With
`t=-a/b`, its simplified mathematical content is

    ∑ n≥0 (t;q²)_n b^n q^(n(n+1)/2)
      / ((q;q)_n (a*q²;q²)_n)
      = (-b*q;q)∞ (t;q²)∞ / (a*q²;q²)∞
          * ∑ n≥0 (-b*q²;q²)_n t^n
              / ((q²;q²)_n (-b*q;q)_(2n)).

The book assumes only `b≠0`, in addition to the chapter convention
`‖q‖<1`.  This is still insufficient: finite denominators may vanish, and
the final series generically has radius one in `t`.  We state the analytic
identity on the natural local domain `‖t‖<1`, prove a denominator-free form,
and recover the source's unsimplified quotient formula on an explicit regular
locus.

The proof exposes the limit of Heine's transformation used by the book.  One
absolutely summable double series has q-binomial rows and Euler columns.
Finite-prefix cancellation converts its two summation orders into the two
sides of the corrected identity.
-/

namespace RNotes.PartII.Chapter01.Entry_1_4_18

open RNotes

/-! ## Source and corrected formulations -/

/-- The hypotheses printed with the corrected entry. -/
def printedDomain (b q : ℂ) : Prop :=
  ‖q‖ < 1 ∧ b ≠ 0

/-- The additional convergence condition required by the transformed
series. -/
def localDomain (a b q : ℂ) : Prop :=
  printedDomain b q ∧ ‖-a / b‖ < 1





















/-- Cancelling `(-b*q;q)_(2n)` against its outside product gives this
right continuation term. -/
noncomputable def extendedRightTerm (a b q : ℂ) (n : ℕ) : ℂ :=
  qPochhammerInfinity (-b * q * q ^ (2 * n)) q *
    RNotes.Upstream.finiteQPoch (-b * q ^ 2) (q ^ 2) n *
      (-a / b) ^ n /
        RNotes.Upstream.finiteQPoch (q ^ 2) (q ^ 2) n





/-! ## Source-domain failure -/



/-! ## The limiting Heine double series -/

/-- The double-series kernel after the source's internal Heine parameter
tends to zero. -/
noncomputable def doubleTerm (a b q : ℂ) (n m : ℕ) : ℂ :=
  qBinomialTerm (-b * q ^ 2) (q ^ 2) (-a / b) n *
    Entry_1_4_6.eulerParameterTerm q b m * (q ^ 2) ^ (n * m)

/-- A row is Euler's product series with parameter `b*(q²)^n`. -/
theorem doubleTerm_eq_rowTerm (a b q : ℂ) (n m : ℕ) :
    doubleTerm a b q n m =
      qBinomialTerm (-b * q ^ 2) (q ^ 2) (-a / b) n *
        Entry_1_4_6.eulerParameterTerm q (b * (q ^ 2) ^ n) m := by
  unfold doubleTerm Entry_1_4_6.eulerParameterTerm
  rw [mul_pow, ← pow_mul]
  ring

/-- A column is the q-binomial series at the shifted argument
`(-a/b)*(q²)^m`. -/
theorem doubleTerm_eq_columnTerm (a b q : ℂ) (n m : ℕ) :
    doubleTerm a b q n m =
      Entry_1_4_6.eulerParameterTerm q b m *
        qBinomialTerm (-b * q ^ 2) (q ^ 2)
          ((-a / b) * (q ^ 2) ^ m) n := by
  unfold doubleTerm qBinomialTerm
  rw [mul_pow, ← pow_mul]
  ring

/-- The mixed q-power can only decrease the norm of a product of the two
one-variable coefficients.  Isolating this estimate keeps elaboration of the
subsequent product-series argument small. -/
theorem norm_doubleTerm_le (a b q : ℂ) (n m : ℕ) (hq : ‖q‖ < 1) :
    ‖doubleTerm a b q n m‖ ≤
      ‖qBinomialTerm (-b * q ^ 2) (q ^ 2) (-a / b) n‖ *
        ‖Entry_1_4_6.eulerParameterTerm q b m‖ := by
  let x := qBinomialTerm (-b * q ^ 2) (q ^ 2) (-a / b) n
  let y := Entry_1_4_6.eulerParameterTerm q b m
  let z := (q ^ 2) ^ (n * m)
  have hz : ‖z‖ ≤ 1 := by
    dsimp [z]
    rw [norm_pow]
    exact pow_le_one₀ (norm_nonneg (q ^ 2))
      (Entry_1_4_14.norm_q_sq_lt_one q hq).le
  change ‖x * y * z‖ ≤ ‖x‖ * ‖y‖
  calc
    ‖x * y * z‖ = (‖x‖ * ‖y‖) * ‖z‖ := by
      rw [norm_mul, norm_mul]
    _ ≤ (‖x‖ * ‖y‖) * 1 :=
      mul_le_mul_of_nonneg_left hz
        (mul_nonneg (norm_nonneg x) (norm_nonneg y))
    _ = ‖x‖ * ‖y‖ := by ring

/-- The limiting double series is absolutely summable on `‖-a/b‖<1`. -/
theorem doubleTerm_summable (a b q : ℂ) (hlocal : localDomain a b q) :
    Summable (Function.uncurry (doubleTerm a b q)) := by
  have hq2 := Entry_1_4_14.norm_q_sq_lt_one q hlocal.1.1
  have hbin := qBinomialSeries_summable
    (-b * q ^ 2) (q ^ 2) (-a / b) hq2 hlocal.2
  have heuler := Entry_1_4_8.eulerParameterSeries_summable q b hlocal.1.1
  have hmajor : Summable (fun p : ℕ × ℕ =>
      ‖qBinomialTerm (-b * q ^ 2) (q ^ 2) (-a / b) p.1‖ *
        ‖Entry_1_4_6.eulerParameterTerm q b p.2‖) :=
    hbin.norm.mul_of_nonneg heuler.norm
      (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)
  apply hmajor.of_norm_bounded
  rintro ⟨n, m⟩
  simpa only [Function.uncurry_apply_pair] using
    norm_doubleTerm_le a b q n m hlocal.1.1

/-! ### Row and column evaluations -/

/-- Euler evaluates a row as the shifted `(-b*q;q)∞` tail. -/
theorem row_eq (a b q : ℂ) (n : ℕ) (hq : ‖q‖ < 1) :
    (∑' m : ℕ, doubleTerm a b q n m) =
      qBinomialTerm (-b * q ^ 2) (q ^ 2) (-a / b) n *
        qPochhammerInfinity (-b * q * q ^ (2 * n)) q := by
  calc
    (∑' m : ℕ, doubleTerm a b q n m) =
        ∑' m : ℕ,
          qBinomialTerm (-b * q ^ 2) (q ^ 2) (-a / b) n *
            Entry_1_4_6.eulerParameterTerm q (b * (q ^ 2) ^ n) m :=
      tsum_congr (doubleTerm_eq_rowTerm a b q n)
    _ = qBinomialTerm (-b * q ^ 2) (q ^ 2) (-a / b) n *
          Entry_1_4_6.eulerParameterSeries q (b * (q ^ 2) ^ n) := by
      rw [Entry_1_4_6.eulerParameterSeries, tsum_mul_left]
    _ = qBinomialTerm (-b * q ^ 2) (q ^ 2) (-a / b) n *
          qPochhammerInfinity (-(b * (q ^ 2) ^ n) * q) q := by
      rw [Entry_1_4_6.eulerParameterSeries_eq_product
        q (b * (q ^ 2) ^ n) hq]
    _ = qBinomialTerm (-b * q ^ 2) (q ^ 2) (-a / b) n *
          qPochhammerInfinity (-b * q * q ^ (2 * n)) q := by
      congr 2
      rw [← pow_mul]
      ring

/-- A row is exactly one term of the extended transformed series. -/
theorem extendedRightTerm_eq_row (a b q : ℂ) (n : ℕ)
    (hq : ‖q‖ < 1) :
    extendedRightTerm a b q n = ∑' m : ℕ, doubleTerm a b q n m := by
  rw [row_eq a b q n hq]
  unfold extendedRightTerm qBinomialTerm qBinomialCoefficient
  ring



/-- A column is the shifted q-binomial series. -/
theorem column_eq (a b q : ℂ) (m : ℕ) :
    (∑' n : ℕ, doubleTerm a b q n m) =
      Entry_1_4_6.eulerParameterTerm q b m *
        qBinomialSeries (-b * q ^ 2) (q ^ 2)
          ((-a / b) * (q ^ 2) ^ m) := by
  calc
    (∑' n : ℕ, doubleTerm a b q n m) =
        ∑' n : ℕ,
          Entry_1_4_6.eulerParameterTerm q b m *
            qBinomialTerm (-b * q ^ 2) (q ^ 2)
              ((-a / b) * (q ^ 2) ^ m) n :=
      tsum_congr fun n => doubleTerm_eq_columnTerm a b q n m
    _ = Entry_1_4_6.eulerParameterTerm q b m *
          qBinomialSeries (-b * q ^ 2) (q ^ 2)
            ((-a / b) * (q ^ 2) ^ m) := by
      rw [qBinomialSeries, tsum_mul_left]



/-! ### Assembly of the corrected identity -/



/-! ## Bridges back to the printed quotients -/









end RNotes.PartII.Chapter01.Entry_1_4_18

end

section
set_option autoImplicit true
set_option relaxedAutoImplicit true

/-!
The larger Chapter 3 import is isolated from the basic q-Pochhammer facade.
-/

namespace RNotes.Upstream





/-- Symmetry of Gaussian binomial coefficients inside their finite range. -/
theorem gaussianBinomial_symm {R : Type*} [CommSemiring R]
    (q : R) (n k : ℕ) (hk : k ≤ n) :
    gaussianBinomial q n k = gaussianBinomial q n (n - k) :=
  RNotesQseries.PartI.Ch03.gaussianBinom_symm q n k hk





/-- Product form of a Gaussian binomial coefficient. -/
theorem gaussianBinomial_mul_finiteQPochhammer {R : Type*} [CommRing R]
    (q : R) (n k : ℕ) (hk : k ≤ n) :
    gaussianBinomial q n k * finiteQPochhammer q k *
        finiteQPochhammer q (n - k) =
      finiteQPochhammer q n :=
  RNotesQseries.PartI.Ch03.gaussianBinom_mul_qPochhammer_eq q n k hk



end RNotes.Upstream

end

section
set_option autoImplicit true
set_option relaxedAutoImplicit true

/-!
# Part II, Entry 1.5.1

Andrews--Berndt, Part II, Entry 1.5.1, printed page 23 (one-based chapter
PDF page 19), states, for arbitrary complex `a`,

    ∑ n≥0 a^n q^(n²)/(q;q)_n
      = (-a*q²;q²)∞ ∑ n≥0 a^n q^(n²)
          / ((q²;q²)_n (-a*q²;q²)_n)
      = (-a*q;q²)∞ ∑ n≥0 a^n q^(n²+n)
          / ((q²;q²)_n (-a*q;q²)_n).

The two right-hand quotient series can have zero finite denominators for
parameters allowed by the source.  We therefore cancel those denominators
against their outside products and prove the resulting everywhere-defined
continuations.  Both continued expressions are evaluated by the common
absolutely summable double series displayed in the book.  Regrouping that
double series by total degree uses Gauss's finite identity

    ∑_{m=0}^k q^m [k choose m]_(q²) = ∏_{j=1}^k (1+q^j).

On the regular locus, finite-prefix factorization recovers both quotient
expressions exactly.
-/

namespace RNotes.PartII.Chapter01.Entry_1_5_1

open RNotes
open scoped BigOperators

/-! ## Gauss's finite convolution identity -/

/-- The Gaussian polynomial sum occurring after a double series is grouped
by total degree. -/
noncomputable def gaussFiniteSum (q : ℂ) (n : ℕ) : ℂ :=
  ∑ k ∈ Finset.range (n + 1),
    q ^ k * RNotes.Upstream.gaussianBinomial (q ^ 2) n k

/-- The defining Pascal recurrence, exposed through the audited facade. -/
theorem gaussianBinomial_succ_succ (q : ℂ) (n k : ℕ) :
    RNotes.Upstream.gaussianBinomial q (n + 1) (k + 1) =
      RNotes.Upstream.gaussianBinomial q n (k + 1) +
        q ^ (n - k) * RNotes.Upstream.gaussianBinomial q n k := by
  rfl

/-- The first Pascal contribution, together with the zero-index term, is
the preceding Gaussian sum. -/
theorem one_add_shifted_gaussian_sum (q : ℂ) (n : ℕ) :
    1 + ∑ k ∈ Finset.range (n + 1),
        q ^ (k + 1) *
          RNotes.Upstream.gaussianBinomial (q ^ 2) n (k + 1) =
      gaussFiniteSum q n := by
  let f : ℕ → ℂ := fun k =>
    q ^ k * RNotes.Upstream.gaussianBinomial (q ^ 2) n k
  calc
    1 + ∑ k ∈ Finset.range (n + 1),
          q ^ (k + 1) *
            RNotes.Upstream.gaussianBinomial (q ^ 2) n (k + 1) =
        1 + ∑ k ∈ Finset.range n, f (k + 1) := by
      rw [Finset.sum_range_succ]
      simp [f,
        RNotesQseries.PartI.Ch03.gaussianBinom_eq_zero_of_lt]
    _ = ∑ k ∈ Finset.range (n + 1), f k := by
      rw [Finset.sum_range_succ']
      simp [f]
      ring
    _ = gaussFiniteSum q n := by rfl

/-- Reflection of the lower Gaussian index evaluates the second Pascal
contribution. -/
theorem reflected_gaussian_sum (q : ℂ) (n : ℕ) :
    (∑ k ∈ Finset.range (n + 1),
        q ^ (k + 1) * (q ^ 2) ^ (n - k) *
          RNotes.Upstream.gaussianBinomial (q ^ 2) n k) =
      q ^ (n + 1) * gaussFiniteSum q n := by
  let f : ℕ → ℂ := fun k =>
    q ^ (k + 1) * (q ^ 2) ^ (n - k) *
      RNotes.Upstream.gaussianBinomial (q ^ 2) n k
  calc
    (∑ k ∈ Finset.range (n + 1),
        q ^ (k + 1) * (q ^ 2) ^ (n - k) *
          RNotes.Upstream.gaussianBinomial (q ^ 2) n k) =
        ∑ k ∈ Finset.range (n + 1), f (n - k) := by
      simpa [f] using (Finset.sum_range_reflect f (n + 1)).symm
    _ = ∑ k ∈ Finset.range (n + 1),
          q ^ (n + 1) *
            (q ^ k * RNotes.Upstream.gaussianBinomial (q ^ 2) n k) := by
      apply Finset.sum_congr rfl
      intro k hk
      have hkn : k ≤ n := by
        simpa using (Finset.mem_range.mp hk)
      have hsymm :=
        (RNotes.Upstream.gaussianBinomial_symm (q ^ 2) n k hkn).symm
      simp only [f, Nat.sub_sub_self hkn]
      rw [hsymm]
      have hpow :
          q ^ (n - k + 1) * (q ^ 2) ^ k =
            q ^ (n + 1) * q ^ k := by
        rw [← pow_mul, ← pow_add, ← pow_add]
        congr 1
        omega
      rw [hpow]
      ring
    _ = q ^ (n + 1) * gaussFiniteSum q n := by
      rw [gaussFiniteSum, Finset.mul_sum]

/-- Gauss's finite sum satisfies the same first-order recurrence as
`∏_{j=1}^n (1+q^j)`. -/
theorem gaussFiniteSum_succ (q : ℂ) (n : ℕ) :
    gaussFiniteSum q (n + 1) =
      (1 + q ^ (n + 1)) * gaussFiniteSum q n := by
  have hfirst := one_add_shifted_gaussian_sum q n
  have hsecond := reflected_gaussian_sum q n
  calc
    gaussFiniteSum q (n + 1) =
        1 + ∑ k ∈ Finset.range (n + 1),
          q ^ (k + 1) *
            RNotes.Upstream.gaussianBinomial (q ^ 2) (n + 1) (k + 1) := by
      rw [gaussFiniteSum, Finset.sum_range_succ']
      simp
      ring
    _ = (1 + ∑ k ∈ Finset.range (n + 1),
          q ^ (k + 1) *
            RNotes.Upstream.gaussianBinomial (q ^ 2) n (k + 1)) +
        ∑ k ∈ Finset.range (n + 1),
          q ^ (k + 1) * (q ^ 2) ^ (n - k) *
            RNotes.Upstream.gaussianBinomial (q ^ 2) n k := by
      simp_rw [gaussianBinomial_succ_succ, mul_add, mul_assoc]
      rw [Finset.sum_add_distrib]
      ring
    _ = gaussFiniteSum q n +
          q ^ (n + 1) * gaussFiniteSum q n := by
      rw [hfirst, hsecond]
    _ = (1 + q ^ (n + 1)) * gaussFiniteSum q n := by ring

/-- Gauss's finite identity in q-Pochhammer form. -/
theorem gaussFiniteSum_eq_finiteProduct (q : ℂ) (n : ℕ) :
    gaussFiniteSum q n =
      RNotes.Upstream.finiteQPoch (-q) q n := by
  induction n with
  | zero =>
      simp [gaussFiniteSum, RNotes.Upstream.finiteQPoch]
  | succ n ih =>
      rw [gaussFiniteSum_succ,
        RNotes.Upstream.finiteQPoch_succ, ih]
      rw [pow_succ]
      ring

/-! ## Source and corrected formulations -/

/-- The standing Chapter 1 condition on the base. -/
def chapterDomain (q : ℂ) : Prop :=
  ‖q‖ < 1





/-- The left summand in Entry 1.5.1. -/
noncomputable def leftTerm (a q : ℂ) (n : ℕ) : ℂ :=
  a ^ n * q ^ (n ^ 2) /
    RNotes.Upstream.finiteQPoch q q n

/-- The left series. -/
noncomputable def leftSeries (a q : ℂ) : ℂ :=
  ∑' n : ℕ, leftTerm a q n





















/-! ## Source-domain failure -/



/-! ## Finite convolution -/

/-- Squaring every finite Euler factor splits it into its positive and
negative base-`q` factors. -/
theorem finiteEulerSquare_split (q : ℂ) (n : ℕ) :
    RNotes.Upstream.finiteQPoch (q ^ 2) (q ^ 2) n =
      RNotes.Upstream.finiteQPoch q q n *
        RNotes.Upstream.finiteQPoch (-q) q n := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [RNotes.Upstream.finiteQPoch_succ,
        RNotes.Upstream.finiteQPoch_succ,
        RNotes.Upstream.finiteQPoch_succ, ih]
      rw [← pow_mul, pow_succ]
      ring

/-- The finite convolution left after total-degree regrouping. -/
noncomputable def finiteConvolution (q : ℂ) (n : ℕ) : ℂ :=
  ∑ k ∈ Finset.range (n + 1),
    q ^ k /
      (RNotes.Upstream.finiteQPoch (q ^ 2) (q ^ 2) k *
        RNotes.Upstream.finiteQPoch (q ^ 2) (q ^ 2) (n - k))

/-- A convolution summand is a Gaussian coefficient divided by the common
finite Euler product. -/
theorem finiteConvolutionTerm_eq_gaussian (q : ℂ) (n k : ℕ)
    (hq : chapterDomain q) (hk : k ≤ n) :
    q ^ k /
        (RNotes.Upstream.finiteQPoch (q ^ 2) (q ^ 2) k *
          RNotes.Upstream.finiteQPoch (q ^ 2) (q ^ 2) (n - k)) =
      q ^ k * RNotes.Upstream.gaussianBinomial (q ^ 2) n k /
        RNotes.Upstream.finiteQPoch (q ^ 2) (q ^ 2) n := by
  have hq2 := Entry_1_4_14.norm_q_sq_lt_one q hq
  have hkden := finiteEulerPochhammer_ne_zero (q ^ 2) hq2 k
  have hrest := finiteEulerPochhammer_ne_zero (q ^ 2) hq2 (n - k)
  have hnden := finiteEulerPochhammer_ne_zero (q ^ 2) hq2 n
  have hgauss := RNotes.Upstream.gaussianBinomial_mul_finiteQPochhammer
    (q ^ 2) n k hk
  have hgauss' :
    RNotes.Upstream.gaussianBinomial (q ^ 2) n k *
          RNotes.Upstream.finiteQPoch (q ^ 2) (q ^ 2) k *
          RNotes.Upstream.finiteQPoch (q ^ 2) (q ^ 2) (n - k) =
        RNotes.Upstream.finiteQPoch (q ^ 2) (q ^ 2) n := by
    simpa only [RNotesQseries.qPoch_q_eq_qPochhammer] using hgauss
  field_simp [hkden, hrest, hnden]
  linear_combination -q ^ k * hgauss'

/-- Gauss's finite identity evaluates the convolution by a single base-`q`
Euler denominator. -/
theorem finiteConvolution_eq (q : ℂ) (n : ℕ) (hq : chapterDomain q) :
    finiteConvolution q n =
      1 / RNotes.Upstream.finiteQPoch q q n := by
  have hq2 := Entry_1_4_14.norm_q_sq_lt_one q hq
  have hQden := finiteEulerPochhammer_ne_zero (q ^ 2) hq2 n
  have hqden := finiteEulerPochhammer_ne_zero q hq n
  have hneg : RNotes.Upstream.finiteQPoch (-q) q n ≠ 0 := by
    intro hz
    have hsplit := finiteEulerSquare_split q n
    rw [hz, mul_zero] at hsplit
    exact hQden hsplit
  calc
    finiteConvolution q n =
        gaussFiniteSum q n /
          RNotes.Upstream.finiteQPoch (q ^ 2) (q ^ 2) n := by
      rw [finiteConvolution, gaussFiniteSum, Finset.sum_div]
      apply Finset.sum_congr rfl
      intro k hk
      exact finiteConvolutionTerm_eq_gaussian q n k hq
        (Nat.le_of_lt_succ (Finset.mem_range.mp hk))
    _ = RNotes.Upstream.finiteQPoch (-q) q n /
          RNotes.Upstream.finiteQPoch (q ^ 2) (q ^ 2) n := by
      rw [gaussFiniteSum_eq_finiteProduct]
    _ = 1 / RNotes.Upstream.finiteQPoch q q n := by
      rw [finiteEulerSquare_split]
      field_simp [hqden, hneg]

/-! ## The common double series -/

/-- The quadratically decaying coefficient on the first axis. -/
noncomputable def squareTerm (a q : ℂ) (n : ℕ) : ℂ :=
  a ^ n * q ^ (n ^ 2) /
    RNotes.Upstream.finiteQPoch (q ^ 2) (q ^ 2) n

/-- The common double-series kernel printed in the source. -/
noncomputable def doubleTerm (a q : ℂ) (n m : ℕ) : ℂ :=
  squareTerm a q n *
    Entry_1_4_6.eulerParameterTerm (q ^ 2) a m *
      (q ^ 2) ^ (n * m)

/-- The first-axis square series is absolutely summable. -/
theorem squareTerm_summable (a q : ℂ) (hq : chapterDomain q) :
    Summable (squareTerm a q) := by
  have h := Entry_1_4_8.leftSeries_summable 0 a q hq
  exact h.congr fun n => by
    unfold squareTerm Entry_1_4_8.leftTerm
    simp [Entry_1_3_2.finiteQPoch_zero_parameter]

/-- The common double series is absolutely summable for every complex
parameter `a`. -/
theorem doubleTerm_summable (a q : ℂ) (hq : chapterDomain q) :
    Summable (Function.uncurry (doubleTerm a q)) := by
  have hq2 := Entry_1_4_14.norm_q_sq_lt_one q hq
  have hsquare := squareTerm_summable a q hq
  have heuler :=
    Entry_1_4_8.eulerParameterSeries_summable (q ^ 2) a hq2
  have hmajor : Summable (fun p : ℕ × ℕ =>
      ‖squareTerm a q p.1‖ *
        ‖Entry_1_4_6.eulerParameterTerm (q ^ 2) a p.2‖) :=
    hsquare.norm.mul_of_nonneg heuler.norm
      (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)
  apply hmajor.of_norm_bounded
  rintro ⟨n, m⟩
  have hcross : ‖q ^ 2‖ ^ (n * m) ≤ 1 :=
    pow_le_one₀ (norm_nonneg (q ^ 2)) hq2.le
  rw [Function.uncurry_apply_pair, doubleTerm,
    norm_mul, norm_mul, norm_pow]
  simpa only [mul_one] using
    (mul_le_mul_of_nonneg_left hcross
      (mul_nonneg (norm_nonneg (squareTerm a q n))
        (norm_nonneg (Entry_1_4_6.eulerParameterTerm (q ^ 2) a m))))

/-! ### Row and column evaluations -/













/-! ### Total-degree regrouping -/

/-- On one antidiagonal, the double kernel separates into the left monomial
and a finite convolution coefficient. -/
theorem doubleTerm_totalDegree (a q : ℂ) (n m k : ℕ)
    (hq : chapterDomain q) (hdegree : n + m = k) :
    doubleTerm a q n m =
      a ^ k * q ^ (k ^ 2) *
        (q ^ m /
          (RNotes.Upstream.finiteQPoch (q ^ 2) (q ^ 2) n *
            RNotes.Upstream.finiteQPoch (q ^ 2) (q ^ 2) m)) := by
  subst k
  unfold doubleTerm squareTerm Entry_1_4_6.eulerParameterTerm
  have hq2 := Entry_1_4_14.norm_q_sq_lt_one q hq
  have hdenn := finiteEulerPochhammer_ne_zero (q ^ 2) hq2 n
  have hdenm := finiteEulerPochhammer_ne_zero (q ^ 2) hq2 m
  have htri :
      (q ^ 2) ^ RNotesQseries.triangular m =
        q ^ (m ^ 2 + m) := by
    rw [← pow_mul, RNotesQseries.two_mul_triangular]
    congr 1
    ring
  have hcross :
      (q ^ 2) ^ (n * m) = q ^ (2 * (n * m)) := by
    rw [← pow_mul]
  rw [htri, hcross]
  field_simp [hdenn, hdenm]
  ring_nf

/-- The sum on one antidiagonal is exactly one left summand. -/
theorem antidiagonalSum_eq_leftTerm (a q : ℂ) (k : ℕ)
    (hq : chapterDomain q) :
    (∑ p ∈ Finset.HasAntidiagonal.antidiagonal k, doubleTerm a q p.1 p.2) =
      leftTerm a q k := by
  have hreflect :
      (∑ n ∈ Finset.range (k + 1),
          q ^ (k - n) /
            (RNotes.Upstream.finiteQPoch (q ^ 2) (q ^ 2) n *
              RNotes.Upstream.finiteQPoch (q ^ 2) (q ^ 2) (k - n))) =
        finiteConvolution q k := by
    let f : ℕ → ℂ := fun n =>
      q ^ n /
        (RNotes.Upstream.finiteQPoch (q ^ 2) (q ^ 2) n *
          RNotes.Upstream.finiteQPoch (q ^ 2) (q ^ 2) (k - n))
    calc
      (∑ n ∈ Finset.range (k + 1),
          q ^ (k - n) /
            (RNotes.Upstream.finiteQPoch (q ^ 2) (q ^ 2) n *
              RNotes.Upstream.finiteQPoch (q ^ 2) (q ^ 2) (k - n))) =
          ∑ n ∈ Finset.range (k + 1), f (k - n) := by
        apply Finset.sum_congr rfl
        intro n hn
        have hnk : n ≤ k :=
          Nat.le_of_lt_succ (Finset.mem_range.mp hn)
        simp only [f, Nat.sub_sub_self hnk]
        rw [mul_comm]
      _ = ∑ n ∈ Finset.range (k + 1), f n := by
        simpa using Finset.sum_range_reflect f (k + 1)
      _ = finiteConvolution q k := by rfl
  calc
    (∑ p ∈ Finset.HasAntidiagonal.antidiagonal k, doubleTerm a q p.1 p.2) =
        ∑ p ∈ Finset.HasAntidiagonal.antidiagonal k,
          a ^ k * q ^ (k ^ 2) *
            (q ^ p.2 /
              (RNotes.Upstream.finiteQPoch (q ^ 2) (q ^ 2) p.1 *
                RNotes.Upstream.finiteQPoch (q ^ 2) (q ^ 2) p.2)) := by
      apply Finset.sum_congr rfl
      intro p hp
      exact doubleTerm_totalDegree a q p.1 p.2 k hq
        (Finset.HasAntidiagonal.mem_antidiagonal.mp hp)
    _ = a ^ k * q ^ (k ^ 2) *
          (∑ p ∈ Finset.HasAntidiagonal.antidiagonal k,
            q ^ p.2 /
              (RNotes.Upstream.finiteQPoch (q ^ 2) (q ^ 2) p.1 *
                RNotes.Upstream.finiteQPoch (q ^ 2) (q ^ 2) p.2)) := by
      rw [Finset.mul_sum]
    _ = a ^ k * q ^ (k ^ 2) * finiteConvolution q k := by
      rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
        hreflect]
    _ = leftTerm a q k := by
      rw [finiteConvolution_eq q k hq]
      unfold leftTerm
      ring

/-- Regrouping the absolutely summable double series by antidiagonals gives
the source's left series. -/
theorem doubleSeries_eq_leftSeries (a q : ℂ) (hq : chapterDomain q) :
    (∑' p : ℕ × ℕ, doubleTerm a q p.1 p.2) =
      leftSeries a q := by
  have hdouble := doubleTerm_summable a q hq
  let e : (Σ k : ℕ, Finset.HasAntidiagonal.antidiagonal k) ≃ ℕ × ℕ :=
    Finset.HasAntidiagonal.sigmaAntidiagonalEquivProd
  have hsigma : Summable (fun x : Σ k : ℕ, Finset.HasAntidiagonal.antidiagonal k =>
      doubleTerm a q (x.2 : ℕ × ℕ).1 (x.2 : ℕ × ℕ).2) := by
    exact e.summable_iff.mpr hdouble
  calc
    (∑' p : ℕ × ℕ, doubleTerm a q p.1 p.2) =
        ∑' x : Σ k : ℕ, Finset.HasAntidiagonal.antidiagonal k,
          doubleTerm a q (x.2 : ℕ × ℕ).1 (x.2 : ℕ × ℕ).2 := by
      exact (e.tsum_eq (fun p : ℕ × ℕ => doubleTerm a q p.1 p.2)).symm
    _ = ∑' k : ℕ, ∑' p : Finset.HasAntidiagonal.antidiagonal k,
          doubleTerm a q (p : ℕ × ℕ).1 (p : ℕ × ℕ).2 := by
      exact hsigma.tsum_sigma' fun _ => (hasSum_fintype _).summable
    _ = ∑' k : ℕ, ∑ p ∈ Finset.HasAntidiagonal.antidiagonal k,
          doubleTerm a q p.1 p.2 := by
      apply tsum_congr
      intro k
      rw [tsum_fintype]
      exact Finset.sum_coe_sort (Finset.HasAntidiagonal.antidiagonal k)
        (fun p : ℕ × ℕ => doubleTerm a q p.1 p.2)
    _ = ∑' k : ℕ, leftTerm a q k := by
      exact tsum_congr fun k => antidiagonalSum_eq_leftTerm a q k hq
    _ = leftSeries a q := by rfl

/-! ## Assembly of the corrected identity -/

/-- Every positive-index left summand vanishes at the zero base. -/
theorem leftTerm_q_zero_succ (a : ℂ) (n : ℕ) :
    leftTerm a 0 (n + 1) = 0 := by
  simp [leftTerm]





/-- The left series has value one at the zero base. -/
@[simp] theorem leftSeries_q_zero (a : ℂ) :
    leftSeries a 0 = 1 := by
  rw [leftSeries, tsum_eq_single 0]
  · simp [leftTerm]
  · intro n hn
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
    exact leftTerm_q_zero_succ a n







/-! ## Bridges back to the printed quotients -/









/-! ## Somos's symmetric form -/



















end RNotes.PartII.Chapter01.Entry_1_5_1

end

section
set_option autoImplicit true
set_option relaxedAutoImplicit true

/-!
# Part II, Entry 1.5.2

Andrews--Berndt, Part II, Entry 1.5.2, printed page 23 (one-based chapter
PDF page 19), states, for arbitrary complex `a`,

    ∑ n≥0 a^(2n) q^(4n²)/(q⁴;q⁴)_n
      = (a*q;q²)∞ ∑ n≥0 a^n q^(n²)
          / ((q²;q²)_n (a*q;q²)_n).

The finite `(a*q;q²)_n` denominator can vanish on the printed parameter
domain.  We cancel it against the outside product and prove the resulting
continuation by the book's limiting double-series mechanism.  Regrouping the
double series uses the finite Rogers--Szegő evaluation

    ∑ k=0..N (-1)^k [N choose k]_Q
      = 0                         if N is odd,
      = (Q;Q²)_(N/2)             if N is even.

This file proves that finite identity from Gaussian Pascal recurrence and
product form before applying it to the analytic series.
-/

namespace RNotes.PartII.Chapter01.Entry_1_5_2

open RNotes
open scoped BigOperators

/-! ## The alternating Gaussian sum -/

/-- The Rogers--Szegő polynomial at `-1`. -/
noncomputable def alternatingGaussianSum (Q : ℂ) (n : ℕ) : ℂ :=
  ∑ k ∈ Finset.range (n + 1),
    (-1 : ℂ) ^ k * RNotes.Upstream.gaussianBinomial Q n k

/-- A factor relation between adjacent Gaussian rows. -/
theorem gaussianBinomial_factor_relation (Q : ℂ) (r j : ℕ)
    (hQ : ‖Q‖ < 1) (hj : j ≤ r) :
    (1 - Q ^ (r + 1 - j)) *
        RNotes.Upstream.gaussianBinomial Q (r + 1) j =
      (1 - Q ^ (r + 1)) *
        RNotes.Upstream.gaussianBinomial Q r j := by
  have hDj := finiteEulerPochhammer_ne_zero Q hQ j
  have hDtail := finiteEulerPochhammer_ne_zero Q hQ (r - j)
  have hC :
      RNotes.Upstream.finiteQPoch Q Q j *
          RNotes.Upstream.finiteQPoch Q Q (r - j) ≠ 0 :=
    mul_ne_zero hDj hDtail
  have hgaussSuccRaw :=
    RNotes.Upstream.gaussianBinomial_mul_finiteQPochhammer
      Q (r + 1) j (by omega)
  have hgaussRaw :=
    RNotes.Upstream.gaussianBinomial_mul_finiteQPochhammer Q r j hj
  have hgaussSucc :
      RNotes.Upstream.gaussianBinomial Q (r + 1) j *
          RNotes.Upstream.finiteQPoch Q Q j *
          RNotes.Upstream.finiteQPoch Q Q (r + 1 - j) =
        RNotes.Upstream.finiteQPoch Q Q (r + 1) := by
    simpa only [RNotesQseries.qPoch_q_eq_qPochhammer] using
      hgaussSuccRaw
  have hgauss :
      RNotes.Upstream.gaussianBinomial Q r j *
          RNotes.Upstream.finiteQPoch Q Q j *
          RNotes.Upstream.finiteQPoch Q Q (r - j) =
        RNotes.Upstream.finiteQPoch Q Q r := by
    simpa only [RNotesQseries.qPoch_q_eq_qPochhammer] using hgaussRaw
  have htail :
      RNotes.Upstream.finiteQPoch Q Q (r + 1 - j) =
        RNotes.Upstream.finiteQPoch Q Q (r - j) *
          (1 - Q ^ (r + 1 - j)) := by
    rw [show r + 1 - j = (r - j) + 1 by omega,
      RNotes.Upstream.finiteQPoch_succ, pow_succ]
    ring
  have htotal :
      RNotes.Upstream.finiteQPoch Q Q (r + 1) =
        RNotes.Upstream.finiteQPoch Q Q r *
          (1 - Q ^ (r + 1)) := by
    rw [RNotes.Upstream.finiteQPoch_succ, pow_succ]
    ring
  apply mul_left_cancel₀ hC
  calc
    (RNotes.Upstream.finiteQPoch Q Q j *
          RNotes.Upstream.finiteQPoch Q Q (r - j)) *
        ((1 - Q ^ (r + 1 - j)) *
          RNotes.Upstream.gaussianBinomial Q (r + 1) j) =
      RNotes.Upstream.gaussianBinomial Q (r + 1) j *
          RNotes.Upstream.finiteQPoch Q Q j *
          RNotes.Upstream.finiteQPoch Q Q (r + 1 - j) := by
      rw [htail]
      ring
    _ = RNotes.Upstream.finiteQPoch Q Q (r + 1) := hgaussSucc
    _ = RNotes.Upstream.finiteQPoch Q Q r *
          (1 - Q ^ (r + 1)) := htotal
    _ = (RNotes.Upstream.finiteQPoch Q Q j *
          RNotes.Upstream.finiteQPoch Q Q (r - j)) *
        ((1 - Q ^ (r + 1)) *
          RNotes.Upstream.gaussianBinomial Q r j) := by
      rw [← hgauss]
      ring

/-- The coefficient form of the Rogers--Szegő three-term recurrence. -/
theorem gaussianBinomial_two_step (Q : ℂ) (r j : ℕ)
    (hQ : ‖Q‖ < 1) (hj : j ≤ r + 1) :
    RNotes.Upstream.gaussianBinomial Q (r + 2) (j + 1) =
      RNotes.Upstream.gaussianBinomial Q (r + 1) (j + 1) +
        RNotes.Upstream.gaussianBinomial Q (r + 1) j -
          (1 - Q ^ (r + 1)) *
            RNotes.Upstream.gaussianBinomial Q r j := by
  rcases Nat.eq_or_lt_of_le hj with rfl | hjlt
  · simp [RNotesQseries.PartI.Ch03.gaussianBinom_eq_zero_of_lt]
  · have hjr : j ≤ r := Nat.le_of_lt_succ hjlt
    rw [Entry_1_5_1.gaussianBinomial_succ_succ Q (r + 1) j]
    have hfactor := gaussianBinomial_factor_relation Q r j hQ hjr
    linear_combination -hfactor

/-- Adding the zero-index term to the shifted alternating sum recovers the
preceding row. -/
theorem one_add_shifted_alternating_sum (Q : ℂ) (n : ℕ) :
    1 + ∑ k ∈ Finset.range (n + 1),
        (-1 : ℂ) ^ (k + 1) *
          RNotes.Upstream.gaussianBinomial Q n (k + 1) =
      alternatingGaussianSum Q n := by
  let f : ℕ → ℂ := fun k =>
    (-1 : ℂ) ^ k * RNotes.Upstream.gaussianBinomial Q n k
  calc
    1 + ∑ k ∈ Finset.range (n + 1),
          (-1 : ℂ) ^ (k + 1) *
            RNotes.Upstream.gaussianBinomial Q n (k + 1) =
        1 + ∑ k ∈ Finset.range n, f (k + 1) := by
      rw [Finset.sum_range_succ]
      simp [f,
        RNotesQseries.PartI.Ch03.gaussianBinom_eq_zero_of_lt]
    _ = ∑ k ∈ Finset.range (n + 1), f k := by
      rw [Finset.sum_range_succ']
      simp [f]
      ring
    _ = alternatingGaussianSum Q n := by rfl

/-- Extending a row by one zero term does not change its alternating sum. -/
theorem extended_alternating_sum (Q : ℂ) (n : ℕ) :
    (∑ k ∈ Finset.range (n + 2),
        (-1 : ℂ) ^ k *
          RNotes.Upstream.gaussianBinomial Q n k) =
      alternatingGaussianSum Q n := by
  rw [Finset.sum_range_succ]
  simp [alternatingGaussianSum,
    RNotesQseries.PartI.Ch03.gaussianBinom_eq_zero_of_lt]

/-- At `x=-1`, the Rogers--Szegő recurrence skips one row. -/
theorem alternatingGaussianSum_two_step (Q : ℂ) (r : ℕ)
    (hQ : ‖Q‖ < 1) :
    alternatingGaussianSum Q (r + 2) =
      (1 - Q ^ (r + 1)) * alternatingGaussianSum Q r := by
  have hrewrite :
      (∑ j ∈ Finset.range (r + 2),
          (-1 : ℂ) ^ (j + 1) *
            RNotes.Upstream.gaussianBinomial Q (r + 2) (j + 1)) =
        ∑ j ∈ Finset.range (r + 2),
          (-1 : ℂ) ^ (j + 1) *
            (RNotes.Upstream.gaussianBinomial Q (r + 1) (j + 1) +
              RNotes.Upstream.gaussianBinomial Q (r + 1) j -
                (1 - Q ^ (r + 1)) *
                  RNotes.Upstream.gaussianBinomial Q r j) := by
    apply Finset.sum_congr rfl
    intro j hj
    rw [gaussianBinomial_two_step Q r j hQ
      (Nat.le_of_lt_succ (Finset.mem_range.mp hj))]
  have hfirst :
      1 + ∑ j ∈ Finset.range (r + 2),
          (-1 : ℂ) ^ (j + 1) *
            RNotes.Upstream.gaussianBinomial Q (r + 1) (j + 1) =
        alternatingGaussianSum Q (r + 1) :=
    one_add_shifted_alternating_sum Q (r + 1)
  have hsecond :
      (∑ j ∈ Finset.range (r + 2),
          (-1 : ℂ) ^ (j + 1) *
            RNotes.Upstream.gaussianBinomial Q (r + 1) j) =
        -alternatingGaussianSum Q (r + 1) := by
    calc
      (∑ j ∈ Finset.range (r + 2),
          (-1 : ℂ) ^ (j + 1) *
            RNotes.Upstream.gaussianBinomial Q (r + 1) j) =
          ∑ j ∈ Finset.range (r + 2),
            -((-1 : ℂ) ^ j *
              RNotes.Upstream.gaussianBinomial Q (r + 1) j) := by
        apply Finset.sum_congr rfl
        intro j _
        rw [pow_succ]
        ring
      _ = -alternatingGaussianSum Q (r + 1) := by
        rw [Finset.sum_neg_distrib, alternatingGaussianSum]
  have hthird :
      (∑ j ∈ Finset.range (r + 2),
          (-1 : ℂ) ^ (j + 1) *
            ((1 - Q ^ (r + 1)) *
              RNotes.Upstream.gaussianBinomial Q r j)) =
        -(1 - Q ^ (r + 1)) * alternatingGaussianSum Q r := by
    calc
      (∑ j ∈ Finset.range (r + 2),
          (-1 : ℂ) ^ (j + 1) *
            ((1 - Q ^ (r + 1)) *
              RNotes.Upstream.gaussianBinomial Q r j)) =
          -(1 - Q ^ (r + 1)) *
            ∑ j ∈ Finset.range (r + 2),
              (-1 : ℂ) ^ j *
                RNotes.Upstream.gaussianBinomial Q r j := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro j _
        rw [pow_succ]
        ring
      _ = -(1 - Q ^ (r + 1)) * alternatingGaussianSum Q r := by
        rw [extended_alternating_sum]
  have hsum :
      (∑ j ∈ Finset.range (r + 2),
          (-1 : ℂ) ^ (j + 1) *
            (RNotes.Upstream.gaussianBinomial Q (r + 1) (j + 1) +
              RNotes.Upstream.gaussianBinomial Q (r + 1) j -
                (1 - Q ^ (r + 1)) *
                  RNotes.Upstream.gaussianBinomial Q r j)) =
        (∑ j ∈ Finset.range (r + 2),
          (-1 : ℂ) ^ (j + 1) *
            RNotes.Upstream.gaussianBinomial Q (r + 1) (j + 1)) +
        (∑ j ∈ Finset.range (r + 2),
          (-1 : ℂ) ^ (j + 1) *
            RNotes.Upstream.gaussianBinomial Q (r + 1) j) -
        ∑ j ∈ Finset.range (r + 2),
          (-1 : ℂ) ^ (j + 1) *
            ((1 - Q ^ (r + 1)) *
              RNotes.Upstream.gaussianBinomial Q r j) := by
    calc
      (∑ j ∈ Finset.range (r + 2),
          (-1 : ℂ) ^ (j + 1) *
            (RNotes.Upstream.gaussianBinomial Q (r + 1) (j + 1) +
              RNotes.Upstream.gaussianBinomial Q (r + 1) j -
                (1 - Q ^ (r + 1)) *
                  RNotes.Upstream.gaussianBinomial Q r j)) =
          ∑ j ∈ Finset.range (r + 2),
            (((-1 : ℂ) ^ (j + 1) *
                RNotes.Upstream.gaussianBinomial Q (r + 1) (j + 1) +
              (-1 : ℂ) ^ (j + 1) *
                RNotes.Upstream.gaussianBinomial Q (r + 1) j) -
              (-1 : ℂ) ^ (j + 1) *
                ((1 - Q ^ (r + 1)) *
                  RNotes.Upstream.gaussianBinomial Q r j)) := by
        apply Finset.sum_congr rfl
        intro j _
        ring
      _ = _ := by
        rw [Finset.sum_sub_distrib, Finset.sum_add_distrib]
  calc
    alternatingGaussianSum Q (r + 2) =
        1 + ∑ j ∈ Finset.range (r + 2),
          (-1 : ℂ) ^ (j + 1) *
            RNotes.Upstream.gaussianBinomial Q (r + 2) (j + 1) := by
      rw [alternatingGaussianSum, Finset.sum_range_succ']
      simp
      ring
    _ = 1 + ∑ j ∈ Finset.range (r + 2),
          (-1 : ℂ) ^ (j + 1) *
            (RNotes.Upstream.gaussianBinomial Q (r + 1) (j + 1) +
              RNotes.Upstream.gaussianBinomial Q (r + 1) j -
                (1 - Q ^ (r + 1)) *
                  RNotes.Upstream.gaussianBinomial Q r j) := by
      rw [hrewrite]
    _ = (1 + ∑ j ∈ Finset.range (r + 2),
          (-1 : ℂ) ^ (j + 1) *
            RNotes.Upstream.gaussianBinomial Q (r + 1) (j + 1)) +
        (∑ j ∈ Finset.range (r + 2),
          (-1 : ℂ) ^ (j + 1) *
            RNotes.Upstream.gaussianBinomial Q (r + 1) j) -
        ∑ j ∈ Finset.range (r + 2),
          (-1 : ℂ) ^ (j + 1) *
            ((1 - Q ^ (r + 1)) *
              RNotes.Upstream.gaussianBinomial Q r j) := by
      rw [hsum]
      ring
    _ = (1 - Q ^ (r + 1)) * alternatingGaussianSum Q r := by
      rw [hfirst, hsecond, hthird]
      ring

/-- The alternating Gaussian sum is zero in odd degree and the odd-factor
finite product in even degree. -/
theorem alternatingGaussianSum_even_odd (Q : ℂ) (n : ℕ)
    (hQ : ‖Q‖ < 1) :
    alternatingGaussianSum Q (2 * n) =
        RNotes.Upstream.finiteQPoch Q (Q ^ 2) n ∧
      alternatingGaussianSum Q (2 * n + 1) = 0 := by
  induction n with
  | zero =>
      simp [alternatingGaussianSum, Finset.sum_range_succ]
  | succ n ih =>
      constructor
      · rw [show 2 * (n + 1) = 2 * n + 2 by omega,
          alternatingGaussianSum_two_step Q (2 * n) hQ, ih.1,
          RNotes.Upstream.finiteQPoch_succ]
        have hpow : Q ^ (2 * n + 1) = Q * (Q ^ 2) ^ n := by
          rw [pow_succ, ← pow_mul]
          ring
        rw [hpow]
        ring
      · rw [show 2 * (n + 1) + 1 = (2 * n + 1) + 2 by omega,
          alternatingGaussianSum_two_step Q (2 * n + 1) hQ, ih.2,
          mul_zero]

/-! ## Source and corrected formulations -/

/-- The standing Chapter 1 condition on the base. -/
def chapterDomain (q : ℂ) : Prop :=
  ‖q‖ < 1

/-- Regularity of the finite denominator in the printed right-hand series. -/
def DenominatorAdmissible (a q : ℂ) : Prop :=
  ∀ n : ℕ,
    RNotes.Upstream.finiteQPoch (a * q) (q ^ 2) n ≠ 0

/-- The left summand in Entry 1.5.2. -/
noncomputable def leftTerm (a q : ℂ) (n : ℕ) : ℂ :=
  a ^ (2 * n) * q ^ (4 * n ^ 2) /
    RNotes.Upstream.finiteQPoch (q ^ 4) (q ^ 4) n

/-- The left series in the entry. -/
noncomputable def leftSeries (a q : ℂ) : ℂ :=
  ∑' n : ℕ, leftTerm a q n

/-- The quotient summand printed on the right-hand side. -/
noncomputable def literalRightTerm (a q : ℂ) (n : ℕ) : ℂ :=
  a ^ n * q ^ (n ^ 2) /
    (RNotes.Upstream.finiteQPoch (q ^ 2) (q ^ 2) n *
      RNotes.Upstream.finiteQPoch (a * q) (q ^ 2) n)

/-- The quotient series printed on the right-hand side. -/
noncomputable def literalRightSeries (a q : ℂ) : ℂ :=
  ∑' n : ℕ, literalRightTerm a q n

/-- The equality exactly as displayed by the source. -/
noncomputable def literalStatement (a q : ℂ) : Prop :=
  leftSeries a q =
    qPochhammerInfinity (a * q) (q ^ 2) * literalRightSeries a q

/-- Cancelling the finite denominator against the outside product leaves a
shifted infinite-product tail. -/
noncomputable def extendedRightTerm (a q : ℂ) (n : ℕ) : ℂ :=
  qPochhammerInfinity (a * q * (q ^ 2) ^ n) (q ^ 2) *
    a ^ n * q ^ (n ^ 2) /
      RNotes.Upstream.finiteQPoch (q ^ 2) (q ^ 2) n

/-- The denominator-free continuation of the printed right-hand side. -/
noncomputable def extendedRightSeries (a q : ℂ) : ℂ :=
  ∑' n : ℕ, extendedRightTerm a q n

/-- The analytic identity after cancellation of the removable finite
denominators. -/
noncomputable def correctedStatement (a q : ℂ) : Prop :=
  leftSeries a q = extendedRightSeries a q

/-! ## Source-domain failure -/



/-! ## Finite convolution -/

/-- The signed finite convolution obtained on a total-degree
antidiagonal. -/
noncomputable def finiteConvolution (Q : ℂ) (n : ℕ) : ℂ :=
  ∑ k ∈ Finset.range (n + 1),
    (-1 : ℂ) ^ k /
      (RNotes.Upstream.finiteQPoch Q Q k *
        RNotes.Upstream.finiteQPoch Q Q (n - k))

/-- A convolution summand is an alternating Gaussian coefficient divided by
the common finite Euler product. -/
theorem finiteConvolutionTerm_eq_gaussian (Q : ℂ) (n k : ℕ)
    (hQ : ‖Q‖ < 1) (hk : k ≤ n) :
    (-1 : ℂ) ^ k /
        (RNotes.Upstream.finiteQPoch Q Q k *
          RNotes.Upstream.finiteQPoch Q Q (n - k)) =
      (-1 : ℂ) ^ k * RNotes.Upstream.gaussianBinomial Q n k /
        RNotes.Upstream.finiteQPoch Q Q n := by
  have hkden := finiteEulerPochhammer_ne_zero Q hQ k
  have hrest := finiteEulerPochhammer_ne_zero Q hQ (n - k)
  have hnden := finiteEulerPochhammer_ne_zero Q hQ n
  have hgauss :=
    RNotes.Upstream.gaussianBinomial_mul_finiteQPochhammer Q n k hk
  have hgauss' :
      RNotes.Upstream.gaussianBinomial Q n k *
          RNotes.Upstream.finiteQPoch Q Q k *
          RNotes.Upstream.finiteQPoch Q Q (n - k) =
        RNotes.Upstream.finiteQPoch Q Q n := by
    simpa only [RNotesQseries.qPoch_q_eq_qPochhammer] using hgauss
  have hbase :
      1 /
          (RNotes.Upstream.finiteQPoch Q Q k *
            RNotes.Upstream.finiteQPoch Q Q (n - k)) =
        RNotes.Upstream.gaussianBinomial Q n k /
          RNotes.Upstream.finiteQPoch Q Q n := by
    field_simp [hkden, hrest, hnden]
    linear_combination -hgauss'
  calc
    (-1 : ℂ) ^ k /
          (RNotes.Upstream.finiteQPoch Q Q k *
            RNotes.Upstream.finiteQPoch Q Q (n - k)) =
        (-1 : ℂ) ^ k *
          (1 /
            (RNotes.Upstream.finiteQPoch Q Q k *
              RNotes.Upstream.finiteQPoch Q Q (n - k))) := by ring
    _ = (-1 : ℂ) ^ k *
          (RNotes.Upstream.gaussianBinomial Q n k /
            RNotes.Upstream.finiteQPoch Q Q n) := by rw [hbase]
    _ = (-1 : ℂ) ^ k * RNotes.Upstream.gaussianBinomial Q n k /
          RNotes.Upstream.finiteQPoch Q Q n := by ring

/-- The finite convolution is the alternating Gaussian sum divided by the
row's common Euler product. -/
theorem finiteConvolution_eq_alternatingGaussianSum (Q : ℂ) (n : ℕ)
    (hQ : ‖Q‖ < 1) :
    finiteConvolution Q n =
      alternatingGaussianSum Q n /
        RNotes.Upstream.finiteQPoch Q Q n := by
  rw [finiteConvolution, alternatingGaussianSum, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro k hk
  exact finiteConvolutionTerm_eq_gaussian Q n k hQ
    (Nat.le_of_lt_succ (Finset.mem_range.mp hk))

/-- In even degree, the alternating convolution leaves one base-`Q²`
Euler denominator. -/
theorem finiteConvolution_even (Q : ℂ) (n : ℕ) (hQ : ‖Q‖ < 1) :
    finiteConvolution Q (2 * n) =
      1 / RNotes.Upstream.finiteQPoch (Q ^ 2) (Q ^ 2) n := by
  have hQ2 := Entry_1_4_14.norm_q_sq_lt_one Q hQ
  have htotal := finiteEulerPochhammer_ne_zero Q hQ (2 * n)
  have heven := finiteEulerPochhammer_ne_zero (Q ^ 2) hQ2 n
  have hsplit :
      RNotes.Upstream.finiteQPoch Q Q (2 * n) =
        RNotes.Upstream.finiteQPoch Q (Q ^ 2) n *
          RNotes.Upstream.finiteQPoch (Q ^ 2) (Q ^ 2) n := by
    simpa [pow_two] using Entry_1_4_6.finitePoch_even_odd Q Q n
  have hodd : RNotes.Upstream.finiteQPoch Q (Q ^ 2) n ≠ 0 := by
    intro hz
    rw [hsplit, hz, zero_mul] at htotal
    exact htotal rfl
  rw [finiteConvolution_eq_alternatingGaussianSum Q (2 * n) hQ,
    (alternatingGaussianSum_even_odd Q n hQ).1, hsplit]
  field_simp [hodd, heven]

/-- In odd degree, the alternating convolution vanishes. -/
theorem finiteConvolution_odd (Q : ℂ) (n : ℕ) (hQ : ‖Q‖ < 1) :
    finiteConvolution Q (2 * n + 1) = 0 := by
  rw [finiteConvolution_eq_alternatingGaussianSum Q (2 * n + 1) hQ,
    (alternatingGaussianSum_even_odd Q n hQ).2, zero_div]

/-! ## The common double series -/

/-- The common double-series kernel arising from the source's limiting
specialization of the q-binomial theorem. -/
noncomputable def doubleTerm (a q : ℂ) (n m : ℕ) : ℂ :=
  Entry_1_5_1.squareTerm a q n *
    Entry_1_4_6.eulerParameterTerm (q ^ 2) (-a / q) m *
      (q ^ 2) ^ (n * m)

/-- The common double series is absolutely summable. -/
theorem doubleTerm_summable (a q : ℂ) (hq : chapterDomain q) :
    Summable (Function.uncurry (doubleTerm a q)) := by
  have hq2 := Entry_1_4_14.norm_q_sq_lt_one q hq
  have hsquare := Entry_1_5_1.squareTerm_summable a q hq
  have heuler :=
    Entry_1_4_8.eulerParameterSeries_summable (q ^ 2) (-a / q) hq2
  have hmajor : Summable (fun p : ℕ × ℕ =>
      ‖Entry_1_5_1.squareTerm a q p.1‖ *
        ‖Entry_1_4_6.eulerParameterTerm (q ^ 2) (-a / q) p.2‖) :=
    hsquare.norm.mul_of_nonneg heuler.norm
      (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)
  apply hmajor.of_norm_bounded
  rintro ⟨n, m⟩
  have hcross : ‖q ^ 2‖ ^ (n * m) ≤ 1 :=
    pow_le_one₀ (norm_nonneg (q ^ 2)) hq2.le
  rw [Function.uncurry_apply_pair, doubleTerm,
    norm_mul, norm_mul, norm_pow]
  simpa only [mul_one] using
    (mul_le_mul_of_nonneg_left hcross
      (mul_nonneg (norm_nonneg (Entry_1_5_1.squareTerm a q n))
        (norm_nonneg
          (Entry_1_4_6.eulerParameterTerm (q ^ 2) (-a / q) m))))

/-! ### Row evaluation -/

/-- Moving the cross power into Euler's parameter identifies a row. -/
theorem doubleTerm_eq_rowTerm (a q : ℂ) (n m : ℕ) :
    doubleTerm a q n m =
      Entry_1_5_1.squareTerm a q n *
        Entry_1_4_6.eulerParameterTerm
          (q ^ 2) ((-a / q) * (q ^ 2) ^ n) m := by
  unfold doubleTerm Entry_1_4_6.eulerParameterTerm
  rw [mul_pow, ← pow_mul]
  ring

/-- Euler's product formula evaluates a row as the shifted product in the
continued right-hand expression. -/
theorem row_eq (a q : ℂ) (n : ℕ)
    (hq : chapterDomain q) (hq0 : q ≠ 0) :
    (∑' m : ℕ, doubleTerm a q n m) =
      Entry_1_5_1.squareTerm a q n *
        qPochhammerInfinity
          (a * q * (q ^ 2) ^ n) (q ^ 2) := by
  have hq2 := Entry_1_4_14.norm_q_sq_lt_one q hq
  calc
    (∑' m : ℕ, doubleTerm a q n m) =
        ∑' m : ℕ, Entry_1_5_1.squareTerm a q n *
          Entry_1_4_6.eulerParameterTerm
            (q ^ 2) ((-a / q) * (q ^ 2) ^ n) m :=
      tsum_congr (doubleTerm_eq_rowTerm a q n)
    _ = Entry_1_5_1.squareTerm a q n *
          Entry_1_4_6.eulerParameterSeries
            (q ^ 2) ((-a / q) * (q ^ 2) ^ n) := by
      rw [Entry_1_4_6.eulerParameterSeries, tsum_mul_left]
    _ = Entry_1_5_1.squareTerm a q n *
          qPochhammerInfinity
            (-((-a / q) * (q ^ 2) ^ n) * (q ^ 2)) (q ^ 2) := by
      rw [Entry_1_4_6.eulerParameterSeries_eq_product
        (q ^ 2) ((-a / q) * (q ^ 2) ^ n) hq2]
    _ = Entry_1_5_1.squareTerm a q n *
          qPochhammerInfinity
            (a * q * (q ^ 2) ^ n) (q ^ 2) := by
      congr 2
      field_simp [hq0]

/-- A row is the corresponding term of the denominator-free continued
right-hand expression. -/
theorem extendedRightTerm_eq_row (a q : ℂ) (n : ℕ)
    (hq : chapterDomain q) (hq0 : q ≠ 0) :
    extendedRightTerm a q n = ∑' m : ℕ, doubleTerm a q n m := by
  rw [row_eq a q n hq hq0]
  unfold extendedRightTerm Entry_1_5_1.squareTerm
  ring

/-! ### Total-degree regrouping -/

/-- On an antidiagonal, the double kernel separates into a homogeneous
monomial and the signed finite convolution coefficient. -/
theorem doubleTerm_totalDegree (a q : ℂ) (n m k : ℕ)
    (hq : chapterDomain q) (hq0 : q ≠ 0) (hdegree : n + m = k) :
    doubleTerm a q n m =
      a ^ k * q ^ (k ^ 2) *
        ((-1 : ℂ) ^ m /
          (RNotes.Upstream.finiteQPoch (q ^ 2) (q ^ 2) n *
            RNotes.Upstream.finiteQPoch (q ^ 2) (q ^ 2) m)) := by
  subst k
  unfold doubleTerm Entry_1_5_1.squareTerm
    Entry_1_4_6.eulerParameterTerm
  have hq2 := Entry_1_4_14.norm_q_sq_lt_one q hq
  have hdenn := finiteEulerPochhammer_ne_zero (q ^ 2) hq2 n
  have hdenm := finiteEulerPochhammer_ne_zero (q ^ 2) hq2 m
  have htri :
      (q ^ 2) ^ RNotesQseries.triangular m =
        q ^ (m ^ 2 + m) := by
    rw [← pow_mul, RNotesQseries.two_mul_triangular]
    congr 1
    ring
  have hcross :
      (q ^ 2) ^ (n * m) = q ^ (2 * (n * m)) := by
    rw [← pow_mul]
  rw [htri, hcross, div_pow]
  field_simp [hq0, hdenn, hdenm]
  ring_nf

/-- The sum on one antidiagonal is its homogeneous monomial times the finite
alternating convolution. -/
theorem antidiagonalSum_eq_finiteConvolution (a q : ℂ) (k : ℕ)
    (hq : chapterDomain q) (hq0 : q ≠ 0) :
    (∑ p ∈ Finset.HasAntidiagonal.antidiagonal k, doubleTerm a q p.1 p.2) =
      a ^ k * q ^ (k ^ 2) * finiteConvolution (q ^ 2) k := by
  have hreflect :
      (∑ n ∈ Finset.range (k + 1),
          (-1 : ℂ) ^ (k - n) /
            (RNotes.Upstream.finiteQPoch (q ^ 2) (q ^ 2) n *
              RNotes.Upstream.finiteQPoch (q ^ 2) (q ^ 2) (k - n))) =
        finiteConvolution (q ^ 2) k := by
    let f : ℕ → ℂ := fun n =>
      (-1 : ℂ) ^ n /
        (RNotes.Upstream.finiteQPoch (q ^ 2) (q ^ 2) n *
          RNotes.Upstream.finiteQPoch (q ^ 2) (q ^ 2) (k - n))
    calc
      (∑ n ∈ Finset.range (k + 1),
          (-1 : ℂ) ^ (k - n) /
            (RNotes.Upstream.finiteQPoch (q ^ 2) (q ^ 2) n *
              RNotes.Upstream.finiteQPoch (q ^ 2) (q ^ 2) (k - n))) =
          ∑ n ∈ Finset.range (k + 1), f (k - n) := by
        apply Finset.sum_congr rfl
        intro n hn
        have hnk : n ≤ k :=
          Nat.le_of_lt_succ (Finset.mem_range.mp hn)
        simp only [f, Nat.sub_sub_self hnk]
        rw [mul_comm]
      _ = ∑ n ∈ Finset.range (k + 1), f n := by
        simpa using Finset.sum_range_reflect f (k + 1)
      _ = finiteConvolution (q ^ 2) k := by rfl
  calc
    (∑ p ∈ Finset.HasAntidiagonal.antidiagonal k, doubleTerm a q p.1 p.2) =
        ∑ p ∈ Finset.HasAntidiagonal.antidiagonal k,
          a ^ k * q ^ (k ^ 2) *
            ((-1 : ℂ) ^ p.2 /
              (RNotes.Upstream.finiteQPoch (q ^ 2) (q ^ 2) p.1 *
                RNotes.Upstream.finiteQPoch (q ^ 2) (q ^ 2) p.2)) := by
      apply Finset.sum_congr rfl
      intro p hp
      exact doubleTerm_totalDegree a q p.1 p.2 k hq hq0
        (Finset.HasAntidiagonal.mem_antidiagonal.mp hp)
    _ = a ^ k * q ^ (k ^ 2) *
          (∑ p ∈ Finset.HasAntidiagonal.antidiagonal k,
            (-1 : ℂ) ^ p.2 /
              (RNotes.Upstream.finiteQPoch (q ^ 2) (q ^ 2) p.1 *
                RNotes.Upstream.finiteQPoch (q ^ 2) (q ^ 2) p.2)) := by
      rw [Finset.mul_sum]
    _ = a ^ k * q ^ (k ^ 2) * finiteConvolution (q ^ 2) k := by
      rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, hreflect]

/-- An even antidiagonal is exactly one term of the source's left series. -/
theorem evenAntidiagonalSum_eq_leftTerm (a q : ℂ) (n : ℕ)
    (hq : chapterDomain q) (hq0 : q ≠ 0) :
    (∑ p ∈ Finset.HasAntidiagonal.antidiagonal (2 * n),
        doubleTerm a q p.1 p.2) = leftTerm a q n := by
  have hq2 := Entry_1_4_14.norm_q_sq_lt_one q hq
  rw [antidiagonalSum_eq_finiteConvolution a q (2 * n) hq hq0,
    finiteConvolution_even (q ^ 2) n hq2]
  unfold leftTerm
  have hpow : q ^ ((2 * n) ^ 2) = q ^ (4 * n ^ 2) := by
    congr 1
    ring
  rw [hpow]
  ring_nf

/-- Every odd antidiagonal vanishes. -/
theorem oddAntidiagonalSum_eq_zero (a q : ℂ) (n : ℕ)
    (hq : chapterDomain q) (hq0 : q ≠ 0) :
    (∑ p ∈ Finset.HasAntidiagonal.antidiagonal (2 * n + 1),
        doubleTerm a q p.1 p.2) = 0 := by
  have hq2 := Entry_1_4_14.norm_q_sq_lt_one q hq
  rw [antidiagonalSum_eq_finiteConvolution a q (2 * n + 1) hq hq0,
    finiteConvolution_odd (q ^ 2) n hq2, mul_zero]

/-- Regrouping the absolutely summable double series by antidiagonals and
then by parity gives the source's left series. -/
theorem doubleSeries_eq_leftSeries (a q : ℂ)
    (hq : chapterDomain q) (hq0 : q ≠ 0) :
    (∑' p : ℕ × ℕ, doubleTerm a q p.1 p.2) = leftSeries a q := by
  have hdouble := doubleTerm_summable a q hq
  let e : (Σ k : ℕ, Finset.HasAntidiagonal.antidiagonal k) ≃ ℕ × ℕ :=
    Finset.HasAntidiagonal.sigmaAntidiagonalEquivProd
  have hsigma : Summable (fun x : Σ k : ℕ, Finset.HasAntidiagonal.antidiagonal k =>
      doubleTerm a q (x.2 : ℕ × ℕ).1 (x.2 : ℕ × ℕ).2) := by
    exact e.summable_iff.mpr hdouble
  let A : ℕ → ℂ := fun k =>
    ∑ p ∈ Finset.HasAntidiagonal.antidiagonal k, doubleTerm a q p.1 p.2
  have houterTsum : Summable (fun k : ℕ =>
      ∑' p : Finset.HasAntidiagonal.antidiagonal k,
        doubleTerm a q (p : ℕ × ℕ).1 (p : ℕ × ℕ).2) := by
    exact hsigma.sigma' fun _ => (hasSum_fintype _).summable
  have hA : Summable A := by
    apply houterTsum.congr
    intro k
    simp only [A]
    rw [tsum_fintype]
    exact Finset.sum_coe_sort (Finset.HasAntidiagonal.antidiagonal k)
      (fun p : ℕ × ℕ => doubleTerm a q p.1 p.2)
  have heven : Summable (fun n : ℕ => A (2 * n)) :=
    hA.comp_injective (fun _ _ h => by omega)
  have hodd : Summable (fun n : ℕ => A (2 * n + 1)) :=
    hA.comp_injective (fun _ _ h => by omega)
  have hparity := tsum_even_add_odd (f := A) heven hodd
  calc
    (∑' p : ℕ × ℕ, doubleTerm a q p.1 p.2) =
        ∑' x : Σ k : ℕ, Finset.HasAntidiagonal.antidiagonal k,
          doubleTerm a q (x.2 : ℕ × ℕ).1 (x.2 : ℕ × ℕ).2 := by
      exact (e.tsum_eq
        (fun p : ℕ × ℕ => doubleTerm a q p.1 p.2)).symm
    _ = ∑' k : ℕ, ∑' p : Finset.HasAntidiagonal.antidiagonal k,
          doubleTerm a q (p : ℕ × ℕ).1 (p : ℕ × ℕ).2 := by
      exact hsigma.tsum_sigma' fun _ => (hasSum_fintype _).summable
    _ = ∑' k : ℕ, A k := by
      apply tsum_congr
      intro k
      simp only [A]
      rw [tsum_fintype]
      exact Finset.sum_coe_sort (Finset.HasAntidiagonal.antidiagonal k)
        (fun p : ℕ × ℕ => doubleTerm a q p.1 p.2)
    _ = (∑' n : ℕ, A (2 * n)) + ∑' n : ℕ, A (2 * n + 1) :=
      hparity.symm
    _ = (∑' n : ℕ, leftTerm a q n) + ∑' _n : ℕ, (0 : ℂ) := by
      rw [tsum_congr fun n => evenAntidiagonalSum_eq_leftTerm a q n hq hq0,
        tsum_congr fun n => oddAntidiagonalSum_eq_zero a q n hq hq0]
    _ = leftSeries a q := by simp [leftSeries]

/-! ## Assembly of the corrected identity -/

/-- Every positive-index left summand vanishes at the zero base. -/
theorem leftTerm_q_zero_succ (a : ℂ) (n : ℕ) :
    leftTerm a 0 (n + 1) = 0 := by
  simp [leftTerm]

/-- Every positive-index continued right summand vanishes at the zero
base. -/
theorem extendedRightTerm_q_zero_succ (a : ℂ) (n : ℕ) :
    extendedRightTerm a 0 (n + 1) = 0 := by
  simp [extendedRightTerm]

/-- The left series has value one at the zero base. -/
@[simp] theorem leftSeries_q_zero (a : ℂ) :
    leftSeries a 0 = 1 := by
  rw [leftSeries, tsum_eq_single 0]
  · simp [leftTerm]
  · intro n hn
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
    exact leftTerm_q_zero_succ a n

/-- The continued right series has value one at the zero base. -/
@[simp] theorem extendedRightSeries_q_zero (a : ℂ) :
    extendedRightSeries a 0 = 1 := by
  rw [extendedRightSeries, tsum_eq_single 0]
  · simp [extendedRightTerm, qPochhammerInfinity, qPochhammerFactor]
  · intro n hn
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
    exact extendedRightTerm_q_zero_succ a n

/-- Row evaluation and total-degree regrouping of the common absolutely
summable double series prove the denominator-free version of Entry 1.5.2. -/
theorem correctedIdentity (a q : ℂ) (hq : chapterDomain q) :
    correctedStatement a q := by
  by_cases hq0 : q = 0
  · subst q
    simp [correctedStatement]
  · have hdouble := doubleTerm_summable a q hq
    have hiter :
        HasSum (fun n : ℕ => ∑' m : ℕ, doubleTerm a q n m)
          (∑' p : ℕ × ℕ, doubleTerm a q p.1 p.2) := by
      exact hdouble.hasSum.prod_fiberwise fun n =>
        (hdouble.prod_factor n).hasSum
    rw [correctedStatement, extendedRightSeries]
    calc
      leftSeries a q =
          ∑' p : ℕ × ℕ, doubleTerm a q p.1 p.2 :=
        (doubleSeries_eq_leftSeries a q hq hq0).symm
      _ = ∑' n : ℕ, ∑' m : ℕ, doubleTerm a q n m :=
        hiter.tsum_eq.symm
      _ = ∑' n : ℕ, extendedRightTerm a q n := by
        exact tsum_congr fun n =>
          (extendedRightTerm_eq_row a q n hq hq0).symm

/-! ## Bridges back to the printed quotient -/

/-- The outside product cancels every regular finite denominator. -/
theorem product_mul_literalRightSeries (a q : ℂ)
    (hq : chapterDomain q) (hden : DenominatorAdmissible a q) :
    qPochhammerInfinity (a * q) (q ^ 2) * literalRightSeries a q =
      extendedRightSeries a q := by
  rw [literalRightSeries, extendedRightSeries, ← tsum_mul_left]
  apply tsum_congr
  intro n
  have hq2 := Entry_1_4_14.norm_q_sq_lt_one q hq
  have hsplit := qPochhammerInfinity_eq_finite_mul_shift
    (a * q) (q ^ 2) hq2 n
  have hEuler := finiteEulerPochhammer_ne_zero (q ^ 2) hq2 n
  have hdenn := hden n
  rw [hsplit]
  unfold literalRightTerm extendedRightTerm
  field_simp [hdenn, hEuler]

/-- On the regular locus, the corrected identity is exactly the quotient
identity printed in Entry 1.5.2. -/
theorem regularLocusIdentity (a q : ℂ)
    (hq : chapterDomain q) (hden : DenominatorAdmissible a q) :
    literalStatement a q := by
  have hcorrected := correctedIdentity a q hq
  rw [correctedStatement] at hcorrected
  rw [literalStatement, product_mul_literalRightSeries a q hq hden]
  exact hcorrected



end RNotes.PartII.Chapter01.Entry_1_5_2

end

section
set_option autoImplicit true
set_option relaxedAutoImplicit true

/-!
# Part I, Entry 11.2.1

Andrews--Berndt, *Ramanujan's Lost Notebook, Part I*, printed p. 252,
one-based PDF p. 256 (lost notebook p. 54).  `G`, `H` are the
Rogers--Ramanujan series (11.1.1)--(11.1.2), printed p. 251 / PDF p. 255.

Transcription (from the rendered page), for `|q| < 1`:

* (11.2.1)  `∑_{n≥0} q^{n^2} / (q)_{2n}       = G(q^4) / (q;q^2)_∞`
* (11.2.2)  `∑_{n≥0} q^{n^2+n} / (q)_{2n+1}   = H(-q)  / (q;q^2)_∞`
* (11.2.3)  `∑_{n≥0} q^{n^2+n} / (q)_{2n}     = G(-q)  / (q;q^2)_∞`
* (11.2.4)  `∑_{n≥0} q^{n^2+2n} / (q)_{2n+1}  = H(q^4) / (q;q^2)_∞`

The Lean propositions are `Entry_11_2_1.part01`--`part04` of
`RNotes.PartI.Chapter11.Statements` (which match the page exactly).

Numerical check (mpmath, 40 digits, q = 0.31+0.22i, -0.45+0.1i, 0.5-0.3i,
series truncated at 120 terms, products at 400 factors, implemented from the
Lean definitions): all four residuals `< 2e-40`.  Verdict: TRUE.

These are Slater's (98), (94), (92), (96); no Slater-list identity beyond the
two Rogers--Ramanujan identities themselves is available in
`qseries_formalization`, so the proofs are left open.
-/

namespace RNotes.PartI.Chapter11.Entry_11_2_1

open RNotes
open RNotes.PartII.Chapter01

local notation "FQ" => RNotes.Upstream.finiteQPoch

private theorem e1121_poch (a q : ℂ) (n : ℕ) :
    poch a q n = FQ a q n :=
  (RNotes.finiteQPoch_eq_prod_range a q n).symm

private theorem e1121_pow_disk (q : ℂ) (hq : ‖q‖ < 1)
    (k : ℕ) (hk : k ≠ 0) : ‖q ^ k‖ < 1 := by
  rw [norm_pow]
  exact pow_lt_one₀ (norm_nonneg q) hq hk

private theorem e1121_even_prefix (q : ℂ) (n : ℕ) :
    poch q q (2 * n) =
      FQ (q ^ 2) (q ^ 2) n * FQ q (q ^ 2) n := by
  rw [e1121_poch, RNotes.finiteQPoch_even_odd]
  rw [show q * q = q ^ 2 by ring]
  exact mul_comm _ _









private theorem e1121_even_finish (q v : ℂ) (k : ℕ) (hq : ‖q‖ < 1)
    (h : v = qPochhammerInfinity q (q ^ 2) *
      (∑' n : ℕ, q ^ (n ^ 2 + k * n) /
        (FQ (q ^ 2) (q ^ 2) n * FQ q (q ^ 2) n))) :
    (∑' n : ℕ, q ^ (n ^ 2 + k * n) / poch q q (2 * n)) =
      v / qPochhammerInfinity q (q ^ 2) := by
  have hq2 := e1121_pow_disk q hq 2 (by decide)
  have hp := RNotes.qPochhammerInfinity_ne_zero_of_norm_lt_one
    q (q ^ 2) hq hq2
  apply (eq_div_iff hp).2
  calc
    (∑' n : ℕ, q ^ (n ^ 2 + k * n) / poch q q (2 * n)) *
        qPochhammerInfinity q (q ^ 2) =
      qPochhammerInfinity q (q ^ 2) *
        (∑' n : ℕ, q ^ (n ^ 2 + k * n) /
          (FQ (q ^ 2) (q ^ 2) n * FQ q (q ^ 2) n)) := by
        simp only [e1121_even_prefix]
        apply mul_comm
    _ = v := h.symm



/-- (11.2.1). -/
theorem entry_11_2_1_part01 (q : ℂ) : part01 q := by
  unfold part01
  intro hq
  change ‖q‖ < 1 at hq
  have hq2 := e1121_pow_disk q hq 2 (by decide)
  have hd : Entry_1_5_2.DenominatorAdmissible 1 q := by
    unfold Entry_1_5_2.DenominatorAdmissible
    intro n
    simpa only [one_mul] using
      RNotes.finiteQPoch_ne_zero_of_norm_lt_one q (q ^ 2) hq hq2 n
  have h := Entry_1_5_2.regularLocusIdentity 1 q hq hd
  unfold Entry_1_5_2.literalStatement at h
  have hL : Entry_1_5_2.leftSeries 1 q = G (q ^ 4) := by
    unfold Entry_1_5_2.leftSeries G
    apply tsum_congr
    intro n
    simp only [Entry_1_5_2.leftTerm, e1121_poch, one_pow, one_mul]
    rw [pow_mul q 4 (n ^ 2)]
  have hR : Entry_1_5_2.literalRightSeries 1 q =
      ∑' n : ℕ, q ^ (n ^ 2 + 0 * n) /
        (FQ (q ^ 2) (q ^ 2) n * FQ q (q ^ 2) n) := by
    unfold Entry_1_5_2.literalRightSeries
    apply tsum_congr
    intro n
    simp only [Entry_1_5_2.literalRightTerm, one_pow, one_mul, zero_mul, add_zero]
  rw [hL, hR, one_mul] at h
  simpa only [zero_mul, add_zero] using e1121_even_finish q (G (q ^ 4)) 0 hq h







end RNotes.PartI.Chapter11.Entry_11_2_1

end


/-!
# Prove2Me node `RamanujanLostNotebook.PartI.entry_11_2_1_a`

Title: Rogers–Ramanujan–Slater series identity (11.2.1).
Source: G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 11, Entry 11.2.1, p. 252, eq. (11.2.1).
Follows from: `RNotes.PartI.Chapter11.Entry_11_2_1.entry_11_2_1_part01` (module `RNotes.PartI.Chapter11.Entry_11_2_1`), which proves the statement def `RNotes.PartI.Chapter11.Entry_11_2_1.part01` of `RNotes/PartI/Chapter11/Statements.lean`, display (11.2.1); this node is part 01 of the four parts of Entry 11.2.1.
Difference: the rnote theorem gives a `tsum` equation under `printedDomain q` (that is `‖q‖ < 1`); the node asks for `HasSum`, so summability of the left-hand series must be proved separately.
Difference: the node adds the conjuncts `qPoch q q (2 * n) ≠ 0` and `qPochInf q (q ^ 2) ≠ 0`, absent from the rnote statement (they follow from `‖q‖ < 1`).
Difference: rnote `poch`, `qPochhammerInfinity` (product of `qPochhammerFactor a q n = 1 - a * q ^ n`) and `G`/`H` are the platform `qPoch`, `qPochInf` and `rrG`/`rrH` with the same formulas; they differ only in name.
-/
namespace RamanujanLostNotebook.PartI
end RamanujanLostNotebook.PartI

open RamanujanLostNotebook.PartI
theorem solution (q : ℂ) (hq : ‖q‖ < 1) :
    (∀ n : ℕ, qPoch q q (2 * n) ≠ 0) ∧
    qPochInf q (q ^ 2) ≠ 0 ∧
    HasSum (fun n : ℕ => q ^ (n ^ 2) / qPoch q q (2 * n))
      (rrG (q ^ 4) / qPochInf q (q ^ 2)) := by
  have hPoch (a t : ℂ) (n : ℕ) :
      qPoch a t n = RNotes.PartI.Chapter11.poch a t n := by
    rfl
  have hInf (a t : ℂ) :
      qPochInf a t = RNotes.qPochhammerInfinity a t := by
    rfl
  have hG (t : ℂ) : rrG t = RNotes.PartI.Chapter11.G t := by
    unfold rrG RNotes.PartI.Chapter11.G
    simp only [hPoch]
  have hF (a t : ℂ) (n : ℕ) :
      qPoch a t n = RNotes.Upstream.finiteQPoch a t n := by
    simpa only [qPoch] using (RNotes.finiteQPoch_eq_prod_range a t n).symm
  have hq2 : ‖q ^ 2‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg q) hq (by norm_num)
  have hEuler : RNotes.qPochhammerInfinity q q ≠ 0 :=
    RNotes.eulerPochhammerInfinity_ne_zero q hq
  have hP : qPochInf q (q ^ 2) ≠ 0 := by
    rw [hInf]
    exact RNotes.qPochhammerInfinity_ne_zero_of_norm_lt_one q (q ^ 2) hq hq2
  obtain ⟨C, hC⟩ :=
    RNotes.PartII.Chapter01.Entry_1_4_3.exists_finiteQPoch_inv_norm_bound
      q q hq hEuler
  have hgeom : Summable (fun n : ℕ => C * ‖q‖ ^ n) :=
    (summable_geometric_of_lt_one (norm_nonneg q) hq).mul_left C
  have hs : Summable (fun n : ℕ => q ^ (n ^ 2) / qPoch q q (2 * n)) := by
    refine Summable.of_norm_bounded hgeom ?_
    intro n
    change ‖q ^ (n ^ 2) / qPoch q q (2 * n)‖ ≤ C * ‖q‖ ^ n
    rw [hF, div_eq_mul_inv, norm_mul, norm_pow]
    have hn : n ≤ n ^ 2 := by
      simpa only [pow_two] using Nat.le_mul_self n
    calc
      ‖q‖ ^ (n ^ 2) * ‖(RNotes.Upstream.finiteQPoch q q (2 * n))⁻¹‖ ≤
          ‖q‖ ^ n * ‖(RNotes.Upstream.finiteQPoch q q (2 * n))⁻¹‖ :=
        mul_le_mul_of_nonneg_right
          (pow_le_pow_of_le_one (norm_nonneg q) hq.le hn) (norm_nonneg _)
      _ ≤ ‖q‖ ^ n * C :=
        mul_le_mul_of_nonneg_left (hC (2 * n)) (pow_nonneg (norm_nonneg q) n)
      _ = C * ‖q‖ ^ n := mul_comm _ _
  have he : (∑' n : ℕ, q ^ (n ^ 2) / qPoch q q (2 * n)) =
      rrG (q ^ 4) / qPochInf q (q ^ 2) := by
    simp only [hPoch, hG, hInf]
    have h := RNotes.PartI.Chapter11.Entry_11_2_1.entry_11_2_1_part01 q
    unfold RNotes.PartI.Chapter11.Entry_11_2_1.part01 at h
    exact h hq
  refine ⟨?_, hP, ?_⟩
  · intro n
    rw [hF]
    exact RNotes.finiteQPoch_ne_zero_of_norm_lt_one q q hq hq (2 * n)
  · rw [← he]
    exact hs.hasSum
