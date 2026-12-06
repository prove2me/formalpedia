-- Prove2me | solution 1 for dbn_real_zeros_of_zeta_halfplane
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-05T18:00:23.178941+00:00
-- url     : https://prove2.me/submissions/fddd4805-be6a-4e33-ad99-a708107e5063

import Mathlib
import Definitions.hex_d7.hex_9a.Def_DeBruijnNewmanHeatFlow

/-!
A Lean 4.33.1 / Mathlib 0df444a port of the de Bruijn-Newman conversion from a zero-free half-plane,
from englishar/riemann-hypothesis-layered (src/Corollaries/DBN, Apache-2.0), itself a port of
DrMurphyIsIn/qrh-debruijn-newman at b96cb435 by Peter W. Murphy (Apache-2.0), with `Lc/` from
nicholasbulka/li-criterion-rh-equivalence-lean at 35df682f (Apache-2.0). Each part keeps its provenance
header. Port changes: modules concatenated in import order; `DBN.Φ`, `DBN.HIntegrand`, `DBN.H` moved to
the definitions bundle; `Finset.prod_le_prod₀` -> `Finset.prod_le_prod`; `posLog_le_posLog` argument;
a shim `DBN.circleAverage_log_norm_port` for the newer `AnalyticOnNhd.circleAverage_log_norm`;
`#print` lines removed; the final theorem renamed `solution`.
-/

section -- Solutions.DBNPort.Lc.XiZeros
/-
Provenance: from nicholasbulka/li-criterion-rh-equivalence-lean
(https://github.com/nicholasbulka/li-criterion-rh-equivalence-lean), commit
35df682f3b709ffe5fbcfdd452dfa964bd622b87, file Lc/XiZeros.lean, as carried unmodified by
DrMurphyIsIn/qrh-debruijn-newman (commit b96cb435c739ef83a541b92e5f9cb53793bb0db7,
lean/Lc/XiZeros.lean).
Licensed under the Apache License, Version 2.0 (https://www.apache.org/licenses/LICENSE-2.0);
see LICENSE and NOTICE in this repository.

Modified in this repository (Apache-2.0, section 4(b)): two build options added after the imports
(`autoImplicit false`, `maxSynthPendingDepth 3`). Nothing else changed.
-/
/-
Copyright (c) 2026 Nicholas Bulka. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nicholas Bulka
-/
/-
  Zeros of the Xi Function

  This file proves AXIOM 1 from LiCriterion.lean:
  The zeros of ξ(s) are exactly the nontrivial zeros of ζ(s).

  Definition (from LiCriterion.lean line 1304):
    ξ(s) = (1/2) * s * (s-1) * Λ₀(s) + (1/2)

  where Λ₀ = completedRiemannZeta₀ is the entire completed zeta function.

  Key identity (proven below):
    ξ(s) = (1/2) * s * (s-1) * Λ(s)

  where Λ = completedRiemannZeta = π^(-s/2) Γ(s/2) ζ(s).

  Reference: Mathlib.NumberTheory.LSeries.RiemannZeta
-/


set_option autoImplicit false
set_option maxSynthPendingDepth 3

/-! ## Key Identity: ξ(s) = (1/2) s(s-1) Λ(s)

We prove that our definition of ξ using Λ₀ is equivalent to the standard
definition using Λ = completedRiemannZeta.

The relationship is:
  Λ₀(s) = Λ(s) + 1/s + 1/(1-s)

Substituting:
  ξ(s) = (1/2) s(s-1) Λ₀(s) + 1/2
       = (1/2) s(s-1) [Λ(s) + 1/s + 1/(1-s)] + 1/2
       = (1/2) s(s-1) Λ(s) + (1/2)(s-1) - (1/2)s + 1/2
       = (1/2) s(s-1) Λ(s) + 0
       = (1/2) s(s-1) Λ(s)
-/

open Complex
open scoped BigOperators

namespace XiZeros

/-- Nontrivial zeros of ζ: zeros in the critical strip 0 < Re(s) < 1 -/
def NontrivialZero : Type :=
  {ρ : ℂ // riemannZeta ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1}

/-- Definition of ξ (matching LiCriterion.lean) -/
noncomputable def riemannXi (s : ℂ) : ℂ :=
  (1 / 2 : ℂ) * s * (s - 1) * completedRiemannZeta₀ s + (1 / 2 : ℂ)

/-- ξ(s) equals (1/2) s(s-1) Λ(s) when s ≠ 0 and s ≠ 1.

This is the standard form of the xi function. -/
lemma xi_eq_half_s_sm1_Lambda {s : ℂ} (hs0 : s ≠ 0) (hs1 : s ≠ 1) :
    riemannXi s = (1 / 2 : ℂ) * s * (s - 1) * completedRiemannZeta s := by
  unfold riemannXi
  have h1ms : 1 - s ≠ 0 := sub_ne_zero.mpr (ne_comm.mpr hs1)
  -- Use the Mathlib equation: Λ = Λ₀ - 1/s - 1/(1-s)
  have h := completedRiemannZeta_eq s
  -- h : completedRiemannZeta s = completedRiemannZeta₀ s - 1 / s - 1 / (1 - s)
  -- So: completedRiemannZeta₀ s = completedRiemannZeta s + 1/s + 1/(1-s)
  rw [h]
  field_simp
  ring

/-- ξ has no zeros at s=0 or s=1 -/
lemma xi_ne_zero_at_trivial_points :
    riemannXi 0 ≠ 0 ∧ riemannXi 1 ≠ 0 := by
  constructor
  · -- ξ(0) = (1/2) * 0 * (-1) * Λ₀(0) + (1/2) = (1/2) ≠ 0
    unfold riemannXi
    norm_num
  · -- ξ(1) = (1/2) * 1 * 0 * Λ₀(1) + (1/2) = (1/2) ≠ 0
    unfold riemannXi
    norm_num

/-! ## Zeros of ξ in the Critical Strip

In the critical strip 0 < Re(s) < 1:
- s ≠ 0 and s ≠ 1, so s(s-1) ≠ 0
- ξ(s) = (1/2) s(s-1) Λ(s), so ξ(s) = 0 ⟺ Λ(s) = 0

And Λ(s) = π^(-s/2) Γ(s/2) ζ(s) where:
- π^(-s/2) ≠ 0 always (exponential)
- Γ(s/2) ≠ 0 for Re(s/2) > 0, i.e., Re(s) > 0 (Γ has no zeros, only poles at ≤ 0)

Therefore: ξ(s) = 0 ⟺ ζ(s) = 0 in the critical strip.
-/

/-- In the critical strip, ζ(s) = 0 implies Λ(s) = 0. -/
lemma zeta_zero_implies_Lambda_zero {s : ℂ} (hs_re_pos : 0 < s.re) (_hs_re_lt : s.re < 1)
    (hzeta : riemannZeta s = 0) : completedRiemannZeta s = 0 := by
  -- Λ(s) = π^(-s/2) Γ(s/2) ζ(s) = ... * 0 = 0
  -- Use riemannZeta s = completedRiemannZeta s / Gammaℝ s
  -- Since riemannZeta s = 0 and Gammaℝ s ≠ 0 (for Re(s) > 0), we get completedRiemannZeta s = 0
  have hs0 : s ≠ 0 := by
    intro h
    rw [h] at hs_re_pos
    simp at hs_re_pos
  rw [riemannZeta_def_of_ne_zero hs0] at hzeta
  exact div_eq_zero_iff.mp hzeta |>.resolve_right (Gammaℝ_ne_zero_of_re_pos hs_re_pos)

/-- In the critical strip, Λ(s) = 0 implies ζ(s) = 0. -/
lemma Lambda_zero_implies_zeta_zero {s : ℂ} (_hs_re_pos : 0 < s.re) (_hs_re_lt : s.re < 1)
    (hs0 : s ≠ 0) (_hs1 : s ≠ 1)
    (hLambda : completedRiemannZeta s = 0) : riemannZeta s = 0 := by
  -- ζ(s) = Λ(s) / Γℝ(s), so if Λ(s) = 0 then ζ(s) = 0
  rw [riemannZeta_def_of_ne_zero hs0, hLambda, zero_div]

/-- If a product is zero and the first factor is nonzero, then the second factor is zero. -/
lemma mul_eq_zero_of_ne_zero_left {a b : ℂ} (ha : a ≠ 0) (hab : a * b = 0) : b = 0 := by
  cases mul_eq_zero.mp hab with
  | inl h => exact absurd h ha
  | inr h => exact h

/-- AXIOM 1: Zeros of ξ are exactly nontrivial zeros of ζ -/
theorem xi_zeros_are_nontrivial_zeros :
    ∀ s : ℂ, riemannXi s = 0 ↔ ∃ ρ : NontrivialZero, s = ρ.val := by
  intro s
  constructor
  · -- Forward: ξ(s) = 0 → s is a nontrivial zero
    intro h_xi
    -- First, s must be in the critical strip
    -- If s = 0 or s = 1, then ξ(s) = 1/2 ≠ 0
    have hs0 : s ≠ 0 := by
      intro heq
      rw [heq] at h_xi
      exact xi_ne_zero_at_trivial_points.1 h_xi
    have hs1 : s ≠ 1 := by
      intro heq
      rw [heq] at h_xi
      exact xi_ne_zero_at_trivial_points.2 h_xi
    -- Use ξ(s) = (1/2) s(s-1) Λ(s)
    rw [xi_eq_half_s_sm1_Lambda hs0 hs1] at h_xi
    -- Since s ≠ 0, s ≠ 1, and (1/2) ≠ 0, we have Λ(s) = 0
    have h_Lambda : completedRiemannZeta s = 0 := by
      have h_half : (1 / 2 : ℂ) ≠ 0 := by norm_num
      have h_s : s ≠ 0 := hs0
      have h_sm1 : s - 1 ≠ 0 := sub_ne_zero.mpr hs1
      have h_prod : (1 / 2 : ℂ) * s * (s - 1) ≠ 0 := by
        exact mul_ne_zero (mul_ne_zero h_half h_s) h_sm1
      exact mul_eq_zero_of_ne_zero_left h_prod h_xi
    -- Prove s is in critical strip using nonvanishing results and functional equation
    have hs_re_lt : s.re < 1 := by
      by_contra h
      push Not at h
      have hz : riemannZeta s ≠ 0 := riemannZeta_ne_zero_of_one_le_re h
      have hG : s.Gammaℝ ≠ 0 := Gammaℝ_ne_zero_of_re_pos (lt_of_lt_of_le zero_lt_one h)
      rw [riemannZeta_def_of_ne_zero hs0, div_ne_zero_iff] at hz
      exact hz.1 h_Lambda
    have hs_re_pos : 0 < s.re := by
      by_contra h
      push Not at h
      have h1ms_re : 1 ≤ (1 - s).re := by simp only [sub_re, one_re]; linarith
      have h1ms_ne_zero : 1 - s ≠ 0 := by
        intro heq
        exact hs1 (sub_eq_zero.mp heq).symm
      have hz : riemannZeta (1 - s) ≠ 0 := riemannZeta_ne_zero_of_one_le_re h1ms_re
      have hL1ms : completedRiemannZeta (1 - s) = 0 := by
        rw [completedRiemannZeta_one_sub s]
        exact h_Lambda
      have hG : (1 - s).Gammaℝ ≠ 0 := Gammaℝ_ne_zero_of_re_pos (by linarith : 0 < (1 - s).re)
      rw [riemannZeta_def_of_ne_zero h1ms_ne_zero, div_ne_zero_iff] at hz
      exact hz.1 hL1ms
    have hzeta : riemannZeta s = 0 :=
      Lambda_zero_implies_zeta_zero hs_re_pos hs_re_lt hs0 hs1 h_Lambda
    exact ⟨⟨s, hzeta, hs_re_pos, hs_re_lt⟩, rfl⟩
  · -- Backward: s is a nontrivial zero → ξ(s) = 0
    intro ⟨ρ, hρ⟩
    obtain ⟨hρ_zero, hρ_re_pos, hρ_re_lt⟩ := ρ.property
    -- ρ is in critical strip, so ρ ≠ 0 and ρ ≠ 1
    have hs0 : ρ.val ≠ 0 := by
      intro heq
      rw [heq] at hρ_re_pos
      simp at hρ_re_pos
    have hs1 : ρ.val ≠ 1 := by
      intro heq
      rw [heq] at hρ_re_lt
      simp at hρ_re_lt
    rw [hρ]
    -- ξ(ρ) = (1/2) ρ(ρ-1) Λ(ρ)
    rw [xi_eq_half_s_sm1_Lambda hs0 hs1]
    -- Since ζ(ρ) = 0, we have Λ(ρ) = 0 (in the critical strip)
    have h_Lambda : completedRiemannZeta ρ.val = 0 :=
      zeta_zero_implies_Lambda_zero hρ_re_pos hρ_re_lt hρ_zero
    rw [h_Lambda]
    ring

end XiZeros
end -- Solutions.DBNPort.Lc.XiZeros

section -- Solutions.DBNPort.Lc.LiCriterion.Basic
/-
Provenance: as carried by DrMurphyIsIn/qrh-debruijn-newman
(https://github.com/DrMurphyIsIn/qrh-debruijn-newman),
commit b96cb435c739ef83a541b92e5f9cb53793bb0db7, file lean/Lc/LiCriterion/Basic.lean:
a trimmed copy of Lc/LiCriterion/Basic.lean from
nicholasbulka/li-criterion-rh-equivalence-lean, commit 35df682f3b709ffe5fbcfdd452dfa964bd622b87
(Apache License, Version 2.0; see LICENSE and NOTICE in this repository).

Modified in this repository (Apache-2.0, section 4(b)): the import renamed to
`Corollaries.DBN.Lc.XiZeros`; two build options added. The three kept declarations are unchanged.
-/
/-
  TRIMMED shim of `Lc/LiCriterion/Basic.lean` from
  https://github.com/nicholasbulka/li-criterion-rh-equivalence-lean at commit
  35df682f3b709ffe5fbcfdd452dfa964bd622b87 (Apache License 2.0, LICENSE in that repository).

  The Arda dbn island imports that 5,159-line module (plus its Hadamard / genus-one closure, about
  23k lines) but uses exactly three of its declarations: `LiCriterion.NontrivialZero`,
  `LiCriterion.riemannXi` and `LiCriterion.xi_zeros_are_nontrivial_zeros`.  This file keeps the
  module name, so every DBN module ports byte-identically, and copies those three declarations
  VERBATIM (upstream lines 100-101, 1236-1237, 1559-1564), with the same `open` lines and the
  same namespace.  The third is proved, as upstream, from `Lc/XiZeros.lean`, which is copied
  unmodified.  Nothing else from upstream is included.  Modification notice (Apache-2.0 sec. 4b):
  all other content of the upstream file was removed.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3

open Complex Real Set Function Filter
open scoped Topology ComplexConjugate

namespace LiCriterion

-- Nontrivial zeros in the critical strip.
--
-- NOTE: this is placed near the top so it can be used by early analytic/M-test lemmas.
noncomputable def NontrivialZero : Type :=
  {ρ : ℂ // riemannZeta ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1}

/-- The Riemann xi function in an entire form: ξ(s) = 1 / 2 · s(s-1) · Λ₀(s) + 1 / 2. -/
noncomputable def riemannXi (s : ℂ) : ℂ :=
  (1 / 2 : ℂ) * s * (s - 1) * completedRiemannZeta₀ s + (1 / 2 : ℂ)

theorem xi_zeros_are_nontrivial_zeros :
  ∀ s : ℂ, riemannXi s = 0 ↔ ∃ ρ : NontrivialZero, s = ρ.val := by
  intro s
  simpa [LiCriterion.riemannXi, XiZeros.riemannXi,
    LiCriterion.NontrivialZero, XiZeros.NontrivialZero] using
    (XiZeros.xi_zeros_are_nontrivial_zeros (s := s))

end LiCriterion
end -- Solutions.DBNPort.Lc.LiCriterion.Basic

section -- Solutions.DBNPort.DBNDefs
/-
Provenance: ported from DrMurphyIsIn/qrh-debruijn-newman
(https://github.com/DrMurphyIsIn/qrh-debruijn-newman),
commit b96cb435c739ef83a541b92e5f9cb53793bb0db7, file lean/dbn/DBNDefs.lean,
which copies it byte-identically from DrMurphyIsIn/Arda (https://github.com/DrMurphyIsIn/Arda),
commit 9d224adfad0b78708dbcc4ab67d451e4b4bda859, file telperion/examples/dbn/lean/DBNDefs.lean.
Author: Peter W. Murphy.
Licensed under the Apache License, Version 2.0 (https://www.apache.org/licenses/LICENSE-2.0);
see LICENSE and NOTICE in this repository.

Modified in this repository (Apache-2.0, section 4(b)): import paths renamed to `Corollaries.DBN.*`;
build options added; unused declarations `Φ_even`, `H_ofReal_im` and
`riemannXi_eq_completedRiemannZeta` removed; a note on where `H₀ = ξ/8` is proved added to the
header, and the header's bullet on the removed ξ bridge deleted.
No statement of a kept declaration was changed. The original header below is kept verbatim; it may
mention declarations or files that this port does not include.
-/
/-
  DBNDefs -- Route C (de Bruijn-Newman) foundations, milestone C2 of
  telperion/docs/RH_ROUTES_ROADMAP_2026-09-16.md section 4.

  Conventions (Polymath15 arXiv:1904.12438 section 1, Rodgers-Tao Forum Math. Pi 8 (2020) e6):

    Φ(u) := ∑_{n ≥ 1} (2π²n⁴e^{9u} − 3πn²e^{5u}) exp(−πn²e^{4u}),
    H_t(z) := ∫_0^∞ e^{tu²} Φ(u) cos(zu) du,

  so that (classically, Titchmarsh 10.1 / Polymath15 eq. (3)) H_0(z) = (1/8) ξ(1/2 + iz/2) with
  ξ(s) = (1/2) s (s−1) π^{−s/2} Γ(s/2) ζ(s).  That representation theorem is not proved in this
  file; it is proved as `dbn_H0_eq_xi` in DBNXi.lean.  Λ (the de Bruijn-Newman constant)
  is deliberately NOT defined in this module (sInf ill-posedness trap: it is only well defined
  after C3 shows the real-zero set {t | all zeros of H_t real} is a non-empty up-set).

  What IS proved here (axiom-clean, see AxiomGuardDBN.lean):
    * summability of the Φ series and of the theta-moment series for every u,
    * the theta-moment functions are differentiable with the termwise derivative,
    * the theta functional equation for the zeroth moment (from Mathlib's
      `jacobiTheta₂_functional_equation`), differentiated twice,
    * Φ is EVEN: Φ(−u) = Φ(u) -- a theorem, not an assumption,
    * Φ is continuous and super-exponentially decaying,
    * the H_t integrand is integrable for every t and z,
    * H_t(z) is real for real z, and H_t(−z) = H_t(z),

  conjecture1_proved = False.  Nothing here claims RH or any bound on Λ.
-/

set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000

open Real MeasureTheory Set Filter Topology

namespace DBN

/-! ### The theta moments `thetaMoment k u = ∑_{n ∈ ℤ} (n²)^k exp(−π n² e^{4u})` -/

/-- The `k`-th theta moment in the Polymath15 variable `u` (`x = e^{4u}`):
`∑_{n ∈ ℤ} (n²)^k exp(−π n² e^{4u})`.  `thetaMoment 0 u = θ(i e^{4u})` is the Jacobi theta value. -/
noncomputable def thetaMoment (k : ℕ) (u : ℝ) : ℝ :=
  ∑' n : ℤ, ((n : ℝ) ^ 2) ^ k * Real.exp (-Real.pi * (n : ℝ) ^ 2 * Real.exp (4 * u))

/-- Summability of the theta-moment series for any `x > 0` (from Mathlib's uniform bound
`summable_pow_mul_jacobiTheta₂_term_bound`). -/
lemma summable_thetaTerm (k : ℕ) {x : ℝ} (hx : 0 < x) :
    Summable (fun n : ℤ ↦ ((n : ℝ) ^ 2) ^ k * Real.exp (-π * (n : ℝ) ^ 2 * x)) := by
  have := summable_pow_mul_jacobiTheta₂_term_bound 0 hx (2 * k)
  refine this.congr fun n ↦ ?_
  rw [Int.cast_abs, pow_mul, sq_abs]
  congr 1
  ring_nf

lemma summable_thetaMoment (k : ℕ) (u : ℝ) :
    Summable (fun n : ℤ ↦ ((n : ℝ) ^ 2) ^ k * Real.exp (-π * (n : ℝ) ^ 2 * Real.exp (4 * u))) :=
  summable_thetaTerm k (Real.exp_pos _)

/-- Termwise differentiation of the theta moments: `(thetaMoment k)' = −4π e^{4u} thetaMoment (k+1)`. -/
lemma hasDerivAt_thetaMoment (k : ℕ) (u : ℝ) :
    HasDerivAt (thetaMoment k) (-4 * π * Real.exp (4 * u) * thetaMoment (k + 1) u) u := by
  have hterm : ∀ (n : ℤ) (v : ℝ), HasDerivAt
      (fun v ↦ ((n : ℝ) ^ 2) ^ k * Real.exp (-π * (n : ℝ) ^ 2 * Real.exp (4 * v)))
      (((n : ℝ) ^ 2) ^ k * (Real.exp (-π * (n : ℝ) ^ 2 * Real.exp (4 * v)) *
        (-π * (n : ℝ) ^ 2 * (Real.exp (4 * v) * 4)))) v := by
    intro n v
    have h1 : HasDerivAt (fun v : ℝ ↦ 4 * v) 4 v := by
      simpa using (hasDerivAt_id v).const_mul (4 : ℝ)
    exact ((h1.exp.const_mul (-π * (n : ℝ) ^ 2)).exp).const_mul _
  set T : ℝ := Real.exp (4 * (u - 1)) with hT
  have hTpos : 0 < T := Real.exp_pos _
  have hsum := (summable_thetaTerm (k + 1) hTpos).mul_left (4 * π * Real.exp (4 * (u + 1)))
  have key := hasDerivAt_tsum_of_isPreconnected
    (u := fun n : ℤ ↦ 4 * π * Real.exp (4 * (u + 1)) *
      (((n : ℝ) ^ 2) ^ (k + 1) * Real.exp (-π * (n : ℝ) ^ 2 * T)))
    (t := Set.Ioo (u - 1) (u + 1)) hsum isOpen_Ioo isPreconnected_Ioo
    (g := fun n v ↦ ((n : ℝ) ^ 2) ^ k * Real.exp (-π * (n : ℝ) ^ 2 * Real.exp (4 * v)))
    (g' := fun n v ↦ ((n : ℝ) ^ 2) ^ k * (Real.exp (-π * (n : ℝ) ^ 2 * Real.exp (4 * v)) *
        (-π * (n : ℝ) ^ 2 * (Real.exp (4 * v) * 4))))
    (fun n v _ ↦ hterm n v) ?_ (y₀ := u) ⟨by linarith, by linarith⟩
    (summable_thetaMoment k u) (y := u) ⟨by linarith, by linarith⟩
  · refine key.congr_deriv ?_
    unfold thetaMoment
    rw [← tsum_mul_left]
    exact tsum_congr fun n ↦ by ring
  · intro n v hv
    have hv1 : Real.exp (4 * v) ≤ Real.exp (4 * (u + 1)) := Real.exp_le_exp.mpr (by linarith [hv.2])
    have hv2 : Real.exp (-π * (n : ℝ) ^ 2 * Real.exp (4 * v)) ≤ Real.exp (-π * (n : ℝ) ^ 2 * T) := by
      apply Real.exp_le_exp.mpr
      have : T ≤ Real.exp (4 * v) := Real.exp_le_exp.mpr (by linarith [hv.1])
      nlinarith [Real.pi_pos, sq_nonneg (n : ℝ), mul_nonneg Real.pi_pos.le (sq_nonneg (n : ℝ))]
    have hrw : ((n : ℝ) ^ 2) ^ k * (Real.exp (-π * (n : ℝ) ^ 2 * Real.exp (4 * v)) *
        (-π * (n : ℝ) ^ 2 * (Real.exp (4 * v) * 4)))
        = -(4 * π * Real.exp (4 * v) *
            (((n : ℝ) ^ 2) ^ (k + 1) * Real.exp (-π * (n : ℝ) ^ 2 * Real.exp (4 * v)))) := by ring
    rw [Real.norm_eq_abs, hrw, abs_neg, abs_of_nonneg (by positivity)]
    gcongr

@[fun_prop]
lemma continuous_thetaMoment (k : ℕ) : Continuous (thetaMoment k) :=
  continuous_iff_continuousAt.mpr fun u ↦ (hasDerivAt_thetaMoment k u).continuousAt

/-! ### The theta functional equation for the zeroth moment -/

/-- The zeroth moment is the Jacobi theta value `θ(i e^{4u}) = jacobiTheta₂ 0 (i e^{4u})`. -/
lemma ofReal_thetaMoment_zero (u : ℝ) :
    ((thetaMoment 0 u : ℝ) : ℂ) = jacobiTheta₂ 0 (Complex.I * (Real.exp (4 * u) : ℂ)) := by
  unfold thetaMoment jacobiTheta₂ jacobiTheta₂_term
  rw [Complex.ofReal_tsum]
  congr 1
  funext n
  rw [pow_zero, one_mul, Complex.ofReal_exp]
  congr 1
  push_cast
  ring_nf
  rw [Complex.I_sq]
  ring

/-- The theta functional equation in the `u` variable: `θ₀(u) = e^{−2u} θ₀(−u)`
(from `jacobiTheta₂_functional_equation` at `z = 0`, `τ = i e^{4u}`). -/
lemma thetaMoment_zero_fe (u : ℝ) :
    thetaMoment 0 u = Real.exp (-2 * u) * thetaMoment 0 (-u) := by
  have hx : (0 : ℝ) ≤ Real.exp (4 * u) := (Real.exp_pos _).le
  have hx0 : (Real.exp (4 * u) : ℂ) ≠ 0 := by exact_mod_cast (Real.exp_pos _).ne'
  have h := jacobiTheta₂_functional_equation 0 (Complex.I * (Real.exp (4 * u) : ℂ))
  simp only [zero_pow two_ne_zero, mul_zero, zero_div, Complex.exp_zero, mul_one] at h
  have e1 : -Complex.I * (Complex.I * (Real.exp (4 * u) : ℂ)) = (Real.exp (4 * u) : ℂ) := by
    ring_nf; rw [Complex.I_sq]; ring
  have e2 : ((Real.exp (4 * u) : ℝ) : ℂ) ^ (1 / 2 : ℂ) = (Real.exp (2 * u) : ℂ) := by
    have : ((1 / 2 : ℝ) : ℂ) = (1 / 2 : ℂ) := by push_cast; ring
    rw [← this, ← Complex.ofReal_cpow hx (1 / 2 : ℝ), ← Real.exp_mul]
    congr 2; ring
  have e3 : -1 / (Complex.I * (Real.exp (4 * u) : ℂ)) = Complex.I * (Real.exp (4 * -u) : ℂ) := by
    rw [show Real.exp (4 * -u) = (Real.exp (4 * u))⁻¹ by rw [← Real.exp_neg]; ring_nf]
    push_cast
    field_simp
    ring_nf
    rw [Complex.I_sq]
  rw [e1, e2, e3] at h
  apply Complex.ofReal_injective
  push_cast
  rw [ofReal_thetaMoment_zero, ofReal_thetaMoment_zero, h, Complex.ofReal_exp, Complex.ofReal_exp]
  push_cast
  rw [show (-2 : ℂ) * u = -(2 * u) by ring, Complex.exp_neg]
  ring

/-- First derivative of the functional equation. -/
lemma thetaMoment_fe_deriv1 (u : ℝ) :
    -4 * π * Real.exp (4 * u) * thetaMoment 1 u
      = -2 * Real.exp (-2 * u) * thetaMoment 0 (-u)
        + 4 * π * Real.exp (-6 * u) * thetaMoment 1 (-u) := by
  have hL := hasDerivAt_thetaMoment 0 u
  have hfun : thetaMoment 0 = fun v ↦ Real.exp (-2 * v) * thetaMoment 0 (-v) :=
    funext thetaMoment_zero_fe
  rw [hfun] at hL
  have h1 : HasDerivAt (fun v : ℝ ↦ Real.exp (-2 * v)) (Real.exp (-2 * u) * (-2)) u := by
    have := ((hasDerivAt_id u).const_mul (-2 : ℝ)).exp
    simpa using this
  have h2 : HasDerivAt (fun v : ℝ ↦ thetaMoment 0 (-v))
      ((-4 * π * Real.exp (4 * -u) * thetaMoment 1 (-u)) * (-1)) u :=
    (hasDerivAt_thetaMoment 0 (-u)).comp u (hasDerivAt_neg u)
  have hR := h1.mul h2
  have key := hL.unique hR
  have e : Real.exp (-2 * u) * Real.exp (4 * -u) = Real.exp (-6 * u) := by
    rw [← Real.exp_add]; ring_nf
  rw [key]
  linear_combination (4 * π * thetaMoment 1 (-u)) * e

/-- Second derivative of the functional equation. -/
lemma thetaMoment_fe_deriv2 (u : ℝ) :
    -16 * π * Real.exp (4 * u) * thetaMoment 1 u + 16 * π ^ 2 * Real.exp (8 * u) * thetaMoment 2 u
      = 4 * Real.exp (-2 * u) * thetaMoment 0 (-u)
        - 32 * π * Real.exp (-6 * u) * thetaMoment 1 (-u)
        + 16 * π ^ 2 * Real.exp (-10 * u) * thetaMoment 2 (-u) := by
  -- left side as a function of `v`
  have hexp4 : ∀ c : ℝ, ∀ v : ℝ, HasDerivAt (fun v : ℝ ↦ Real.exp (c * v)) (Real.exp (c * v) * c) v := by
    intro c v
    have := ((hasDerivAt_id v).const_mul c).exp
    simpa using this
  have hL : HasDerivAt (fun v ↦ -4 * π * Real.exp (4 * v) * thetaMoment 1 v)
      ((-4 * π * (Real.exp (4 * u) * 4)) * thetaMoment 1 u
        + (-4 * π * Real.exp (4 * u)) * (-4 * π * Real.exp (4 * u) * thetaMoment 2 u)) u :=
    ((hexp4 4 u).const_mul (-4 * π)).mul (hasDerivAt_thetaMoment 1 u)
  have hneg : ∀ k : ℕ, HasDerivAt (fun v : ℝ ↦ thetaMoment k (-v))
      ((-4 * π * Real.exp (4 * -u) * thetaMoment (k + 1) (-u)) * (-1)) u :=
    fun k ↦ (hasDerivAt_thetaMoment k (-u)).comp u (hasDerivAt_neg u)
  have hR : HasDerivAt (fun v ↦ -2 * Real.exp (-2 * v) * thetaMoment 0 (-v)
      + 4 * π * Real.exp (-6 * v) * thetaMoment 1 (-v))
      ((-2 * (Real.exp (-2 * u) * -2)) * thetaMoment 0 (-u)
        + (-2 * Real.exp (-2 * u)) * ((-4 * π * Real.exp (4 * -u) * thetaMoment 1 (-u)) * (-1))
       + ((4 * π * (Real.exp (-6 * u) * -6)) * thetaMoment 1 (-u)
        + (4 * π * Real.exp (-6 * u)) * ((-4 * π * Real.exp (4 * -u) * thetaMoment 2 (-u)) * (-1)))) u :=
    (((hexp4 (-2) u).const_mul (-2)).mul (hneg 0)).add
      (((hexp4 (-6) u).const_mul (4 * π)).mul (hneg 1))
  have hfun : (fun v ↦ -4 * π * Real.exp (4 * v) * thetaMoment 1 v)
      = fun v ↦ -2 * Real.exp (-2 * v) * thetaMoment 0 (-v)
        + 4 * π * Real.exp (-6 * v) * thetaMoment 1 (-v) := funext thetaMoment_fe_deriv1
  rw [hfun] at hL
  have key := hL.unique hR
  have e1 : Real.exp (-2 * u) * Real.exp (4 * -u) = Real.exp (-6 * u) := by
    rw [← Real.exp_add]; ring_nf
  have e2 : Real.exp (-6 * u) * Real.exp (4 * -u) = Real.exp (-10 * u) := by
    rw [← Real.exp_add]; ring_nf
  have e3 : Real.exp (4 * u) * Real.exp (4 * u) = Real.exp (8 * u) := by
    rw [← Real.exp_add]; ring_nf
  linear_combination key - (8 * π * thetaMoment 1 (-u)) * e1
    + (16 * π ^ 2 * thetaMoment 2 (-u)) * e2 - (16 * π ^ 2 * thetaMoment 2 u) * e3

/-! ### The Polymath15 function `Φ` -/


/-- The positive-integer part of a theta-moment series is summable. -/
lemma summable_thetaTerm_pnat (k : ℕ) {x : ℝ} (hx : 0 < x) :
    Summable (fun n : ℕ+ ↦ ((n : ℝ) ^ 2) ^ k * Real.exp (-π * (n : ℝ) ^ 2 * x)) := by
  have hinj : Function.Injective (fun n : ℕ+ ↦ (n : ℤ)) :=
    fun a b h ↦ by simpa using h
  have := (summable_thetaTerm k hx).comp_injective hinj
  refine this.congr fun n ↦ ?_
  simp

/-- Summability of the `Φ` series for every `u`. -/
lemma summable_Φ_term (u : ℝ) :
    Summable (fun n : ℕ+ ↦
      (2 * π ^ 2 * (n : ℝ) ^ 4 * Real.exp (9 * u) - 3 * π * (n : ℝ) ^ 2 * Real.exp (5 * u))
        * Real.exp (-π * (n : ℝ) ^ 2 * Real.exp (4 * u))) := by
  have h2 := (summable_thetaTerm_pnat 2 (Real.exp_pos (4 * u))).mul_left (2 * π ^ 2 * Real.exp (9 * u))
  have h1 := (summable_thetaTerm_pnat 1 (Real.exp_pos (4 * u))).mul_left (3 * π * Real.exp (5 * u))
  refine (h2.sub h1).congr fun n ↦ ?_
  ring

/-- For `k ≥ 1` the `ℤ`-moment is twice the `ℕ+`-moment (the `n = 0` term vanishes, terms even). -/
lemma thetaMoment_eq_two_mul_pnat (k : ℕ) (hk : 0 < k) (u : ℝ) :
    thetaMoment k u = 2 * ∑' n : ℕ+, ((n : ℝ) ^ 2) ^ k * Real.exp (-π * (n : ℝ) ^ 2 * Real.exp (4 * u)) := by
  unfold thetaMoment
  rw [tsum_int_eq_zero_add_two_mul_tsum_pnat
    (f := fun n : ℤ ↦ ((n : ℝ) ^ 2) ^ k * Real.exp (-π * (n : ℝ) ^ 2 * Real.exp (4 * u)))
    (fun n ↦ by simp) (summable_thetaMoment k u)]
  simp [zero_pow hk.ne']

/-- `Φ` in terms of the theta moments: `Φ(u) = π² e^{9u} θ₂(u) − (3/2) π e^{5u} θ₁(u)`. -/
lemma Φ_eq (u : ℝ) :
    Φ u = π ^ 2 * Real.exp (9 * u) * thetaMoment 2 u - 3 / 2 * π * Real.exp (5 * u) * thetaMoment 1 u := by
  rw [thetaMoment_eq_two_mul_pnat 2 (by norm_num), thetaMoment_eq_two_mul_pnat 1 (by norm_num)]
  unfold Φ
  have h2 := (summable_thetaTerm_pnat 2 (Real.exp_pos (4 * u))).mul_left (2 * π ^ 2 * Real.exp (9 * u))
  have h1 := (summable_thetaTerm_pnat 1 (Real.exp_pos (4 * u))).mul_left (3 * π * Real.exp (5 * u))
  rw [show π ^ 2 * Real.exp (9 * u) * (2 * ∑' n : ℕ+, ((n : ℝ) ^ 2) ^ 2 * Real.exp (-π * (n : ℝ) ^ 2 * Real.exp (4 * u)))
      - 3 / 2 * π * Real.exp (5 * u) * (2 * ∑' n : ℕ+, ((n : ℝ) ^ 2) ^ 1 * Real.exp (-π * (n : ℝ) ^ 2 * Real.exp (4 * u)))
      = (2 * π ^ 2 * Real.exp (9 * u)) * ∑' n : ℕ+, ((n : ℝ) ^ 2) ^ 2 * Real.exp (-π * (n : ℝ) ^ 2 * Real.exp (4 * u))
      - (3 * π * Real.exp (5 * u)) * ∑' n : ℕ+, ((n : ℝ) ^ 2) ^ 1 * Real.exp (-π * (n : ℝ) ^ 2 * Real.exp (4 * u)) by ring]
  rw [← tsum_mul_left, ← tsum_mul_left, ← h2.tsum_sub h1]
  congr 1
  funext n
  ring

/-- **`Φ` is even.**  A theorem (via the theta functional equation), not an assumption. -/
theorem Φ_neg (u : ℝ) : Φ (-u) = Φ u := by
  rw [Φ_eq, Φ_eq]
  have d1 := thetaMoment_fe_deriv1 u
  have d2 := thetaMoment_fe_deriv2 u
  have e9 : Real.exp (9 * u) = Real.exp u * Real.exp (8 * u) := by rw [← Real.exp_add]; ring_nf
  have e5 : Real.exp (5 * u) = Real.exp u * Real.exp (4 * u) := by rw [← Real.exp_add]; ring_nf
  have e9' : Real.exp (9 * -u) = Real.exp u * Real.exp (-10 * u) := by rw [← Real.exp_add]; ring_nf
  have e5' : Real.exp (5 * -u) = Real.exp u * Real.exp (-6 * u) := by rw [← Real.exp_add]; ring_nf
  rw [e9, e5, e9', e5']
  linear_combination (-(Real.exp u) / 16) * d2 - (Real.exp u / 8) * d1


@[fun_prop]
lemma continuous_Φ : Continuous Φ := by
  have : Φ = fun u ↦ π ^ 2 * Real.exp (9 * u) * thetaMoment 2 u
      - 3 / 2 * π * Real.exp (5 * u) * thetaMoment 1 u := funext Φ_eq
  rw [this]
  fun_prop

/-! ### Decay of `Φ` -/

/-- The constant `∑_{n ≥ 1} (2π²n⁴ + 3πn²) exp(−πn²/2)` in the decay bound for `Φ`. -/
noncomputable def ΦBoundConst : ℝ :=
  ∑' n : ℕ+, (2 * π ^ 2 * (n : ℝ) ^ 4 + 3 * π * (n : ℝ) ^ 2) * Real.exp (-π * (n : ℝ) ^ 2 * (1 / 2))

lemma ΦBoundConst_nonneg : 0 ≤ ΦBoundConst :=
  tsum_nonneg fun n ↦ by positivity

lemma summable_ΦBoundConst_term :
    Summable (fun n : ℕ+ ↦
      (2 * π ^ 2 * (n : ℝ) ^ 4 + 3 * π * (n : ℝ) ^ 2) * Real.exp (-π * (n : ℝ) ^ 2 * (1 / 2))) := by
  have h2 := (summable_thetaTerm_pnat 2 (by norm_num : (0 : ℝ) < 1 / 2)).mul_left (2 * π ^ 2)
  have h1 := (summable_thetaTerm_pnat 1 (by norm_num : (0 : ℝ) < 1 / 2)).mul_left (3 * π)
  refine (h2.add h1).congr fun n ↦ ?_
  ring

/-- **Super-exponential decay of `Φ`**: for `u ≥ 0`,
`|Φ(u)| ≤ ΦBoundConst · e^{9u} · exp(−(π/2) e^{4u})`. -/
theorem abs_Φ_le {u : ℝ} (hu : 0 ≤ u) :
    |Φ u| ≤ ΦBoundConst * (Real.exp (9 * u) * Real.exp (-(π / 2) * Real.exp (4 * u))) := by
  set K : ℝ := Real.exp (9 * u) * Real.exp (-(π / 2) * Real.exp (4 * u)) with hK
  have hs := summable_Φ_term u
  have he : (1 : ℝ) ≤ Real.exp (4 * u) := Real.one_le_exp (by linarith)
  have h5 : Real.exp (5 * u) ≤ Real.exp (9 * u) := Real.exp_le_exp.mpr (by linarith)
  have hbound : ∀ n : ℕ+,
      |(2 * π ^ 2 * (n : ℝ) ^ 4 * Real.exp (9 * u) - 3 * π * (n : ℝ) ^ 2 * Real.exp (5 * u))
        * Real.exp (-π * (n : ℝ) ^ 2 * Real.exp (4 * u))|
      ≤ K * ((2 * π ^ 2 * (n : ℝ) ^ 4 + 3 * π * (n : ℝ) ^ 2) * Real.exp (-π * (n : ℝ) ^ 2 * (1 / 2))) := by
    intro n
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr n.pos
    have hn : (1 : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith
    have hexp : Real.exp (-π * (n : ℝ) ^ 2 * Real.exp (4 * u))
        ≤ Real.exp (-(π / 2) * Real.exp (4 * u)) * Real.exp (-π * (n : ℝ) ^ 2 * (1 / 2)) := by
      rw [← Real.exp_add]
      apply Real.exp_le_exp.mpr
      nlinarith [Real.pi_pos, mul_nonneg (sub_nonneg.mpr hn) (sub_nonneg.mpr he)]
    have hA : |2 * π ^ 2 * (n : ℝ) ^ 4 * Real.exp (9 * u) - 3 * π * (n : ℝ) ^ 2 * Real.exp (5 * u)|
        ≤ Real.exp (9 * u) * (2 * π ^ 2 * (n : ℝ) ^ 4 + 3 * π * (n : ℝ) ^ 2) := by
      refine (abs_sub _ _).trans ?_
      rw [abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)]
      nlinarith [mul_le_mul_of_nonneg_left h5 (by positivity : (0 : ℝ) ≤ 3 * π * (n : ℝ) ^ 2)]
    rw [abs_mul, abs_of_pos (Real.exp_pos _)]
    calc |2 * π ^ 2 * (n : ℝ) ^ 4 * Real.exp (9 * u) - 3 * π * (n : ℝ) ^ 2 * Real.exp (5 * u)|
          * Real.exp (-π * (n : ℝ) ^ 2 * Real.exp (4 * u))
        ≤ (Real.exp (9 * u) * (2 * π ^ 2 * (n : ℝ) ^ 4 + 3 * π * (n : ℝ) ^ 2))
          * (Real.exp (-(π / 2) * Real.exp (4 * u)) * Real.exp (-π * (n : ℝ) ^ 2 * (1 / 2))) :=
          mul_le_mul hA hexp (Real.exp_pos _).le (by positivity)
      _ = _ := by rw [hK]; ring
  calc |Φ u| = ‖∑' n : ℕ+, (2 * π ^ 2 * (n : ℝ) ^ 4 * Real.exp (9 * u) - 3 * π * (n : ℝ) ^ 2 * Real.exp (5 * u))
        * Real.exp (-π * (n : ℝ) ^ 2 * Real.exp (4 * u))‖ := by rw [Real.norm_eq_abs]; rfl
    _ ≤ ∑' n : ℕ+, ‖(2 * π ^ 2 * (n : ℝ) ^ 4 * Real.exp (9 * u) - 3 * π * (n : ℝ) ^ 2 * Real.exp (5 * u))
        * Real.exp (-π * (n : ℝ) ^ 2 * Real.exp (4 * u))‖ := norm_tsum_le_tsum_norm hs.norm
    _ ≤ ∑' n : ℕ+, K * ((2 * π ^ 2 * (n : ℝ) ^ 4 + 3 * π * (n : ℝ) ^ 2)
        * Real.exp (-π * (n : ℝ) ^ 2 * (1 / 2))) := by
        refine hs.norm.tsum_le_tsum (fun n ↦ ?_) (summable_ΦBoundConst_term.mul_left K)
        rw [Real.norm_eq_abs]; exact hbound n
    _ = K * ΦBoundConst := tsum_mul_left
    _ = ΦBoundConst * K := mul_comm _ _

/-! ### Integrability of the heat-flow integrand -/

/-- `exp(a u² + b u) · exp(−(π/2) e^{4u})` is integrable on `(0, ∞)` for every `a, b`
(the double-exponential factor beats any Gaussian growth). -/
lemma integrableOn_exp_quad_mul_exp_neg_exp (a b : ℝ) :
    IntegrableOn (fun u : ℝ ↦ Real.exp (a * u ^ 2 + b * u) * Real.exp (-(π / 2) * Real.exp (4 * u)))
      (Ioi 0) := by
  apply integrable_of_isBigO_exp_neg (b := 1) one_pos
  · exact Continuous.continuousOn (by fun_prop)
  · have hfun : (fun u : ℝ ↦ Real.exp (a * u ^ 2 + b * u) * Real.exp (-(π / 2) * Real.exp (4 * u)))
        = fun u ↦ Real.exp (a * u ^ 2 + b * u + -(π / 2) * Real.exp (4 * u)) := by
      funext u; rw [← Real.exp_add]
    rw [hfun]
    apply Real.isBigO_exp_comp_exp_comp.mpr
    apply Filter.Tendsto.isBoundedUnder_le_atBot
    have hfact : ((fun u : ℝ ↦ a * u ^ 2 + b * u + -(π / 2) * Real.exp (4 * u)) - fun u ↦ -1 * u)
        = fun u ↦ Real.exp (4 * u) *
            (a * (u ^ 2 * Real.exp (-(4 * u))) + (b + 1) * (u * Real.exp (-(4 * u))) - π / 2) := by
      funext u
      simp only [Pi.sub_apply]
      rw [Real.exp_neg]
      field_simp
      ring
    rw [hfact]
    have h4 : Tendsto (fun u : ℝ ↦ 4 * u) atTop atTop := tendsto_id.const_mul_atTop (by norm_num)
    apply Filter.Tendsto.atTop_mul_neg (by linarith [Real.pi_pos] : -(π / 2) < 0)
    · exact Real.tendsto_exp_atTop.comp h4
    · have h2 : Tendsto (fun u : ℝ ↦ u ^ 2 * Real.exp (-(4 * u))) atTop (𝓝 0) := by
        have := ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 2).comp h4).const_mul (1 / 16)
        rw [mul_zero] at this
        refine this.congr fun u ↦ ?_
        simp only [Function.comp]
        ring
      have h1 : Tendsto (fun u : ℝ ↦ u * Real.exp (-(4 * u))) atTop (𝓝 0) := by
        have := ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp h4).const_mul (1 / 4)
        rw [mul_zero] at this
        refine this.congr fun u ↦ ?_
        simp only [Function.comp]
        ring
      have := ((h2.const_mul a).add (h1.const_mul (b + 1))).sub_const (π / 2)
      simpa using this

/-- `‖cos w‖ ≤ exp ‖w‖` for complex `w`. -/
lemma norm_cos_le_exp_norm (w : ℂ) : ‖Complex.cos w‖ ≤ Real.exp ‖w‖ := by
  have him := Complex.abs_im_le_norm w
  have h1 : ‖Complex.exp (w * Complex.I)‖ ≤ Real.exp ‖w‖ := by
    rw [Complex.norm_exp]
    apply Real.exp_le_exp.mpr
    simp only [Complex.mul_re, Complex.I_re, mul_zero, Complex.I_im, mul_one, zero_sub]
    linarith [neg_abs_le w.im]
  have h2 : ‖Complex.exp (-w * Complex.I)‖ ≤ Real.exp ‖w‖ := by
    rw [Complex.norm_exp]
    apply Real.exp_le_exp.mpr
    simp only [Complex.mul_re, Complex.neg_re, Complex.I_re, mul_zero, Complex.neg_im, Complex.I_im,
      mul_one, zero_sub, neg_neg]
    linarith [le_abs_self w.im]
  calc ‖Complex.cos w‖ = ‖(Complex.exp (w * Complex.I) + Complex.exp (-w * Complex.I)) / 2‖ := rfl
    _ = ‖Complex.exp (w * Complex.I) + Complex.exp (-w * Complex.I)‖ / 2 := by
        rw [norm_div, Complex.norm_two]
    _ ≤ (Real.exp ‖w‖ + Real.exp ‖w‖) / 2 := by
        gcongr
        exact (norm_add_le _ _).trans (add_le_add h1 h2)
    _ = Real.exp ‖w‖ := by ring

/-! ### The heat-flow family `H_t` -/



@[fun_prop]
lemma continuous_HIntegrand (t : ℝ) (z : ℂ) : Continuous (HIntegrand t z) := by
  unfold HIntegrand
  fun_prop

/-- **The `H_t` integrand is integrable on `(0, ∞)` for every `t ∈ ℝ` and `z ∈ ℂ`.** -/
theorem integrableOn_HIntegrand (t : ℝ) (z : ℂ) : IntegrableOn (HIntegrand t z) (Ioi 0) := by
  have hg := (integrableOn_exp_quad_mul_exp_neg_exp t (9 + ‖z‖)).const_mul ΦBoundConst
  refine hg.mono' (continuous_HIntegrand t z).aestronglyMeasurable ?_
  rw [ae_restrict_iff' measurableSet_Ioi]
  refine Eventually.of_forall fun u hu ↦ ?_
  have hu0 : (0 : ℝ) ≤ u := le_of_lt hu
  have hcos : ‖Complex.cos (z * u)‖ ≤ Real.exp (‖z‖ * u) := by
    refine (norm_cos_le_exp_norm _).trans ?_
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hu0]
  have hΦ := abs_Φ_le hu0
  have hC := ΦBoundConst_nonneg
  unfold HIntegrand
  rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_pos (Real.exp_pos _)]
  calc Real.exp (t * u ^ 2) * |Φ u| * ‖Complex.cos (z * u)‖
      ≤ Real.exp (t * u ^ 2) * (ΦBoundConst * (Real.exp (9 * u) * Real.exp (-(π / 2) * Real.exp (4 * u))))
          * Real.exp (‖z‖ * u) := by gcongr
    _ = ΦBoundConst * (Real.exp (t * u ^ 2 + (9 + ‖z‖) * u) * Real.exp (-(π / 2) * Real.exp (4 * u))) := by
        rw [Real.exp_add, add_mul, Real.exp_add]; ring

/-- `H_t` is even in `z`. -/
theorem H_neg (t : ℝ) (z : ℂ) : H t (-z) = H t z := by
  unfold H HIntegrand
  simp only [neg_mul, Complex.cos_neg]

/-- On the real axis `H_t` is the real integral `∫_0^∞ e^{tu²} Φ(u) cos(xu) du` (cast to `ℂ`). -/
theorem H_ofReal (t x : ℝ) :
    H t x = ((∫ u in Ioi (0 : ℝ), Real.exp (t * u ^ 2) * Φ u * Real.cos (x * u) : ℝ) : ℂ) := by
  have hfun : (fun u ↦ HIntegrand t x u)
      = fun u ↦ ((Real.exp (t * u ^ 2) * Φ u * Real.cos (x * u) : ℝ) : ℂ) := by
    funext u
    unfold HIntegrand
    push_cast
    ring
  unfold H
  rw [hfun]
  exact integral_ofReal


/-! ### The `ξ` vocabulary bridge -/


/-! ### `H_t` is entire -/

/-- `‖sin w‖ ≤ exp ‖w‖` for complex `w`. -/
lemma norm_sin_le_exp_norm (w : ℂ) : ‖Complex.sin w‖ ≤ Real.exp ‖w‖ := by
  have him := Complex.abs_im_le_norm w
  have h1 : ‖Complex.exp (w * Complex.I)‖ ≤ Real.exp ‖w‖ := by
    rw [Complex.norm_exp]
    apply Real.exp_le_exp.mpr
    simp only [Complex.mul_re, Complex.I_re, mul_zero, Complex.I_im, mul_one, zero_sub]
    linarith [neg_abs_le w.im]
  have h2 : ‖Complex.exp (-w * Complex.I)‖ ≤ Real.exp ‖w‖ := by
    rw [Complex.norm_exp]
    apply Real.exp_le_exp.mpr
    simp only [Complex.mul_re, Complex.neg_re, Complex.I_re, mul_zero, Complex.neg_im, Complex.I_im,
      mul_one, zero_sub, neg_neg]
    linarith [le_abs_self w.im]
  calc ‖Complex.sin w‖
      = ‖(Complex.exp (-w * Complex.I) - Complex.exp (w * Complex.I)) * Complex.I / 2‖ := rfl
    _ = ‖Complex.exp (-w * Complex.I) - Complex.exp (w * Complex.I)‖ / 2 := by
        rw [norm_div, norm_mul, Complex.norm_I, mul_one, Complex.norm_two]
    _ ≤ (Real.exp ‖w‖ + Real.exp ‖w‖) / 2 := by
        gcongr
        exact (norm_sub_le _ _).trans (add_le_add h2 h1)
    _ = Real.exp ‖w‖ := by ring

/-- The `z`-derivative of the `H_t` integrand: `e^{tu²} Φ(u) · (−u sin(zu))`. -/
noncomputable def HIntegrand' (t : ℝ) (z : ℂ) (u : ℝ) : ℂ :=
  ((Real.exp (t * u ^ 2) : ℝ) : ℂ) * ((Φ u : ℝ) : ℂ) * (-Complex.sin (z * u) * u)

lemma hasDerivAt_HIntegrand (t u : ℝ) (z : ℂ) :
    HasDerivAt (fun w ↦ HIntegrand t w u) (HIntegrand' t z u) z := by
  have h : HasDerivAt (fun w : ℂ ↦ Complex.cos (w * u)) (-Complex.sin (z * u) * u) z := by
    have := ((hasDerivAt_id z).mul_const (u : ℂ)).ccos
    simpa using this
  exact h.const_mul _

@[fun_prop]
lemma continuous_HIntegrand' (t : ℝ) (z : ℂ) : Continuous (HIntegrand' t z) := by
  unfold HIntegrand'
  fun_prop

/-- **`H_t` is complex-differentiable at every `z₀`**, with derivative
`∫_0^∞ e^{tu²} Φ(u) (−u sin(z₀u)) du` (differentiation under the integral sign, dominated on
the unit ball around `z₀` by the integrable majorant of `integrableOn_exp_quad_mul_exp_neg_exp`). -/
theorem hasDerivAt_H (t : ℝ) (z₀ : ℂ) :
    HasDerivAt (H t) (∫ u in Set.Ioi (0 : ℝ), HIntegrand' t z₀ u) z₀ := by
  have hC := ΦBoundConst_nonneg
  have hbound := (integrableOn_exp_quad_mul_exp_neg_exp t (11 + ‖z₀‖)).const_mul ΦBoundConst
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume.restrict (Set.Ioi 0))
    (F := fun z u ↦ HIntegrand t z u) (F' := fun z u ↦ HIntegrand' t z u)
    (s := Metric.ball z₀ 1) (Metric.ball_mem_nhds z₀ one_pos)
    (Eventually.of_forall fun z ↦ (continuous_HIntegrand t z).aestronglyMeasurable)
    (integrableOn_HIntegrand t z₀)
    (continuous_HIntegrand' t z₀).aestronglyMeasurable ?_ hbound
    (Eventually.of_forall fun u z _ ↦ hasDerivAt_HIntegrand t u z)).2
  rw [ae_restrict_iff' measurableSet_Ioi]
  refine Eventually.of_forall fun u hu z hz ↦ ?_
  have hu0 : (0 : ℝ) ≤ u := le_of_lt hu
  have hz' : ‖z‖ ≤ ‖z₀‖ + 1 := by
    have := Metric.mem_ball.mp hz
    rw [Complex.dist_eq] at this
    calc ‖z‖ = ‖z₀ + (z - z₀)‖ := by congr 1; ring
      _ ≤ ‖z₀‖ + ‖z - z₀‖ := norm_add_le _ _
      _ ≤ ‖z₀‖ + 1 := by linarith
  have hsin : ‖-Complex.sin (z * u) * u‖ ≤ Real.exp ((‖z₀‖ + 2) * u) := by
    rw [norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hu0]
    have h1 : ‖Complex.sin (z * u)‖ ≤ Real.exp ((‖z₀‖ + 1) * u) := by
      refine (norm_sin_le_exp_norm _).trans ?_
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hu0]
      exact Real.exp_le_exp.mpr (by nlinarith)
    have h2 : u ≤ Real.exp u := by linarith [Real.add_one_le_exp u]
    calc ‖Complex.sin (z * u)‖ * u ≤ Real.exp ((‖z₀‖ + 1) * u) * Real.exp u :=
          mul_le_mul h1 h2 hu0 (Real.exp_pos _).le
      _ = Real.exp ((‖z₀‖ + 2) * u) := by rw [← Real.exp_add]; ring_nf
  have hΦ := abs_Φ_le hu0
  have e : Real.exp (9 * u) * Real.exp ((‖z₀‖ + 2) * u) = Real.exp ((11 + ‖z₀‖) * u) := by
    rw [← Real.exp_add]; ring_nf
  show ‖HIntegrand' t z u‖ ≤ _
  unfold HIntegrand'
  rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_pos (Real.exp_pos _)]
  calc Real.exp (t * u ^ 2) * |Φ u| * ‖-Complex.sin (z * u) * u‖
      ≤ Real.exp (t * u ^ 2)
          * (ΦBoundConst * (Real.exp (9 * u) * Real.exp (-(π / 2) * Real.exp (4 * u))))
          * Real.exp ((‖z₀‖ + 2) * u) := by gcongr
    _ = ΦBoundConst * (Real.exp (t * u ^ 2 + (11 + ‖z₀‖) * u)
          * Real.exp (-(π / 2) * Real.exp (4 * u))) := by
        rw [Real.exp_add, ← e]; ring

/-- **`H_t` is entire** for every `t ∈ ℝ`. -/
theorem differentiable_H (t : ℝ) : Differentiable ℂ (H t) :=
  fun z ↦ (hasDerivAt_H t z).differentiableAt

end DBN
end -- Solutions.DBNPort.DBNDefs

section -- Solutions.DBNPort.DBNStep
/-
Provenance: ported from DrMurphyIsIn/qrh-debruijn-newman
(https://github.com/DrMurphyIsIn/qrh-debruijn-newman),
commit b96cb435c739ef83a541b92e5f9cb53793bb0db7, file lean/dbn/DBNStep.lean,
which copies it byte-identically from DrMurphyIsIn/Arda (https://github.com/DrMurphyIsIn/Arda),
commit 9d224adfad0b78708dbcc4ab67d451e4b4bda859, file telperion/examples/dbn/lean/DBNStep.lean.
Author: Peter W. Murphy.
Licensed under the Apache License, Version 2.0 (https://www.apache.org/licenses/LICENSE-2.0);
see LICENSE and NOTICE in this repository.

Modified in this repository (Apache-2.0, section 4(b)): build options added; four unused
declarations removed (`shiftAvg_conj`, `eq_zero_of_conj_factor`, `EvenHadamardData.ofMultipliable`,
`shiftAvg_real_zeros`).
No statement of a kept declaration was changed. The original header below is kept verbatim; it may
mention declarations or files that this port does not include.
-/
/-
  DBNStep -- the discrete de Bruijn step (Route C / C3, obligation L4 of
  telperion/docs/DESIGN_RH_dbn_debruijn_real_zeros_2026-09-22.md, section 2.2), developed
  against an ABSTRACT even Hadamard product so that it can be wired to the Hadamard
  factorisation (obligation L3e, `DBNHadamard.lean`, NOT on this island yet) later.

  The vertical-shift average of an entire function `f` is

    (T_δ f)(z) = (f(z + iδ) + f(z − iδ)) / 2          (`DBN.shiftAvg δ f`).

  On the kernel side `T_δ` is multiplication by `cosh(δu)` (`DBNHeatApprox.Gδ_succ`), which is why
  it is the right discretisation of the heat flow `e^{tu²}`; the `1 − ε D²` discretisation only
  preserves a zero strip and does not contract it (memo section 2.3), and is NOT used anywhere.

  **The step lemma** (`EvenHadamardData.shiftAvg_zero_im_sq_le`).  Let `f` be real
  (`f (conj z) = conj (f z)`) and carry even Hadamard data

    f z = lim_n c · z^{2m} · ∏_{k<n} (1 − z² τ_k²)       (`EvenHadamardData f`),

  (`τ k` the reciprocal of the `k`-th zero, one per `±` pair, `τ k = 0` a trivial factor).  If
  every zero of `f` satisfies `(Im z)² ≤ Δ2`, then for every `δ > 0` every zero `w` of `T_δ f`
  satisfies `(Im w)² ≤ max (Δ2 − δ²) 0`.

  Proof (memo section 2.2, made factor-by-factor).  Reality of `f` gives the conjugate expansion
  `f z = lim conj c · z^{2m} ∏ (1 − z² conj(τ_k)²)` for free, so
  `‖f z‖² = lim ‖c‖² ‖z‖^{4m} ∏_k Q_k(z)` with `Q_k(z) = ‖1 − z²τ_k²‖ ‖1 − z² conj(τ_k)²‖`.
  For `τ ≠ 0`, `ρ = τ⁻¹`, `Q(z) = ‖τ‖⁴ (‖z − ρ‖ ‖z − conj ρ‖)(‖z + ρ‖ ‖z + conj ρ‖)`, and for a
  conjugate pair `(‖z − σ‖ ‖z − conj σ‖)² = (a² + Y² + q²)² − 4Y²q²` (`a = Re z − Re σ`,
  `Y = Im z`, `q = Im σ`), a parabola in `Y²`.  At `z = w ± iδ` with `y = Im w > 0` the
  difference of the two values is `8 y δ (y² + δ² + a² − q²)`, positive as soon as
  `y² + δ² > Δ2 ≥ q²`.  So every factor strictly grows from `w − iδ` to `w + iδ`, the partial
  ratios are monotone, and `‖f(w + iδ)‖ > ‖f(w − iδ)‖`, which forbids `f(w + iδ) = −f(w − iδ)`.

  Iterating (`zero_im_sq_le_of_shiftAvg_iterate`) contracts `Δ2` by `δ²` per step.

  Everything here is abstract complex analysis: it imports only Mathlib and mentions neither `Φ`
  nor `H_t`.  WHAT IS NOT HERE: the Hadamard factorisation itself (that the de Bruijn
  approximants carry `EvenHadamardData` is obligation L3, open), the zero strip of `H_0`
  (obligation L1, open), and de Bruijn's theorem.  Nothing here proves RH.
  conjecture1_proved = False.
-/

set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000

open Complex ComplexConjugate Filter Topology

namespace DBN

/-! ### The vertical-shift average `T_δ` -/

/-- The vertical-shift average `(T_δ f)(z) = (f(z + iδ) + f(z − iδ)) / 2`. -/
noncomputable def shiftAvg (δ : ℝ) (f : ℂ → ℂ) (z : ℂ) : ℂ :=
  (f (z + I * δ) + f (z - I * δ)) / 2

/-- `T_δ` preserves entire functions. -/
lemma differentiable_shiftAvg {f : ℂ → ℂ} (hf : Differentiable ℂ f) (δ : ℝ) :
    Differentiable ℂ (shiftAvg δ f) := by
  have h1 : Differentiable ℂ (fun z : ℂ ↦ f (z + I * δ)) :=
    hf.comp (differentiable_id.add_const _)
  have h2 : Differentiable ℂ (fun z : ℂ ↦ f (z - I * δ)) :=
    hf.comp (differentiable_id.sub_const _)
  exact (h1.add h2).div_const 2

/-- `T_δ` preserves even functions. -/
lemma shiftAvg_neg {f : ℂ → ℂ} (hf : ∀ z, f (-z) = f z) (δ : ℝ) (z : ℂ) :
    shiftAvg δ f (-z) = shiftAvg δ f z := by
  unfold shiftAvg
  rw [show -z + I * δ = -(z - I * δ) by ring, show -z - I * δ = -(z + I * δ) by ring, hf, hf,
    add_comm]


/-! ### Partial products -/

/-- If one factor of a product sequence vanishes, its limit vanishes. -/
lemma eq_zero_of_tendsto_prod_of_eq_zero {R : Type*} [CommMonoidWithZero R] [TopologicalSpace R]
    [T2Space R] {X : R} {g : ℕ → R} {L : R}
    (h : Tendsto (fun n : ℕ ↦ X * ∏ k ∈ Finset.range n, g k) atTop (𝓝 L)) {k₀ : ℕ}
    (hk₀ : g k₀ = 0) : L = 0 := by
  have hev : (fun _ : ℕ ↦ (0 : R)) =ᶠ[atTop] fun n ↦ X * ∏ k ∈ Finset.range n, g k := by
    filter_upwards [eventually_gt_atTop k₀] with n hn
    rw [Finset.prod_eq_zero (Finset.mem_range.mpr hn) hk₀, mul_zero]
  exact tendsto_nhds_unique h (tendsto_const_nhds.congr' hev)

/-- A product sequence with nonzero limit has no zero term. -/
lemma prod_ne_zero_of_tendsto {R : Type*} [CommMonoidWithZero R] [NoZeroDivisors R] [Nontrivial R]
    [TopologicalSpace R] [T2Space R] {X : R} {g : ℕ → R} {L : R}
    (h : Tendsto (fun n : ℕ ↦ X * ∏ k ∈ Finset.range n, g k) atTop (𝓝 L)) (hL : L ≠ 0)
    (n : ℕ) : X * ∏ k ∈ Finset.range n, g k ≠ 0 := by
  intro h0
  rcases mul_eq_zero.mp h0 with hX | hP
  · apply hL
    refine tendsto_nhds_unique h ?_
    simp only [hX, zero_mul]
    exact tendsto_const_nhds
  · obtain ⟨k, -, hgk⟩ := Finset.prod_eq_zero_iff.mp hP
    exact hL (eq_zero_of_tendsto_prod_of_eq_zero h hgk)

/-! ### Abstract even Hadamard data -/

/-- **Abstract even Hadamard data** for `f : ℂ → ℂ`: a constant `c`, a multiplicity `m` of the
zero at the origin (of order `2m`), and reciprocal zeros `τ k` (one per `±` pair, with
multiplicity; `τ k = 0` encodes a trivial factor `1`), such that the partial products
`c z^{2m} ∏_{k<n} (1 − z² τ_k²)` converge pointwise to `f z`.

This is the shape the Hadamard factorisation of an even entire function of order `< 2` produces
(memo section 2.4; obligation L3e), weakened to pointwise convergence along `Finset.range`, which
is all the step lemma uses.  No summability of `τ` and no growth bound are recorded: they are
L3's business, not L4's. -/
structure EvenHadamardData (f : ℂ → ℂ) where
  /-- the leading constant -/
  c : ℂ
  /-- half the order of the zero of `f` at the origin -/
  m : ℕ
  /-- reciprocals of the nonzero zeros, one per `±` pair, with multiplicity (`0` = trivial) -/
  τ : ℕ → ℂ
  /-- the partial products converge pointwise to `f` -/
  tendsto_prod : ∀ z : ℂ,
    Tendsto (fun n : ℕ ↦ c * z ^ (2 * m) * ∏ k ∈ Finset.range n, (1 - z ^ 2 * τ k ^ 2))
      atTop (𝓝 (f z))

namespace EvenHadamardData

variable {f : ℂ → ℂ} (D : EvenHadamardData f)
include D

/-- A function with even Hadamard data is even. -/
lemma even (z : ℂ) : f (-z) = f z := by
  have h := D.tendsto_prod z
  have hfun : (fun n : ℕ ↦ D.c * (-z) ^ (2 * D.m) * ∏ k ∈ Finset.range n, (1 - (-z) ^ 2 * D.τ k ^ 2))
      = fun n : ℕ ↦ D.c * z ^ (2 * D.m) * ∏ k ∈ Finset.range n, (1 - z ^ 2 * D.τ k ^ 2) := by
    funext n
    rw [(even_two_mul D.m).neg_pow, neg_sq]
  exact tendsto_nhds_unique (D.tendsto_prod (-z)) (hfun ▸ h)

/-- The zeros of the factors are zeros of `f`. -/
lemma eq_zero_of_factor {z : ℂ} {k : ℕ} (hk : 1 - z ^ 2 * D.τ k ^ 2 = 0) : f z = 0 :=
  eq_zero_of_tendsto_prod_of_eq_zero (D.tendsto_prod z) hk

/-- `τ k⁻¹` is a zero of `f` when `τ k ≠ 0`. -/
lemma apply_inv_eq_zero {k : ℕ} (hk : D.τ k ≠ 0) : f (D.τ k)⁻¹ = 0 := by
  apply D.eq_zero_of_factor (k := k)
  rw [inv_pow, inv_mul_cancel₀ (pow_ne_zero 2 hk), sub_self]

/-- The degenerate case: no zero at the origin and only trivial factors means `f` is constant. -/
lemma eq_const (hm : D.m = 0) (hτ : ∀ k, D.τ k = 0) (z : ℂ) : f z = D.c := by
  refine tendsto_nhds_unique (D.tendsto_prod z) ?_
  simp only [hm, hτ, mul_zero, pow_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, mul_one, sub_zero, Finset.prod_const_one]
  exact tendsto_const_nhds

/-- For a REAL function, reality hands over the conjugate expansion for free:
`f z = lim conj c · z^{2m} ∏ (1 − z² conj(τ_k)²)`. -/
lemma tendsto_prod_conj (hreal : ∀ z, f (conj z) = conj (f z)) (z : ℂ) :
    Tendsto (fun n : ℕ ↦ conj D.c * z ^ (2 * D.m) *
      ∏ k ∈ Finset.range n, (1 - z ^ 2 * conj (D.τ k) ^ 2)) atTop (𝓝 (f z)) := by
  have h := (Complex.continuous_conj.tendsto _).comp (D.tendsto_prod (conj z))
  rw [hreal, Complex.conj_conj] at h
  refine h.congr fun n ↦ ?_
  simp only [Function.comp_apply, map_mul, map_pow, map_prod, map_sub, map_one,
    Complex.conj_conj]


end EvenHadamardData

/-- **Adapter for the Hadamard factorisation (L3)**: even Hadamard data from an unconditional
product identity `f z = c z^{2m} P z` with `HasProd (fun k ↦ 1 − z² τ_k²) (P z)` for every `z`
(the form `hasProdLocallyUniformlyOn_one_add` yields pointwise). -/
noncomputable def EvenHadamardData.ofHasProd {f : ℂ → ℂ} (c : ℂ) (m : ℕ) (τ : ℕ → ℂ)
    (P : ℂ → ℂ) (hP : ∀ z, HasProd (fun k ↦ 1 - z ^ 2 * τ k ^ 2) (P z))
    (hf : ∀ z, f z = c * z ^ (2 * m) * P z) : EvenHadamardData f where
  c := c
  m := m
  τ := τ
  tendsto_prod z := by
    rw [hf z]
    exact ((hP z).tendsto_prod_nat).const_mul (c * z ^ (2 * m))


/-! ### The factor modulus `Q_τ` and the conjugate-pair parabola -/

/-- The factor modulus `Q_τ(z) = ‖1 − z²τ²‖ · ‖1 − z² conj(τ)²‖`. -/
noncomputable def hadQ (τ z : ℂ) : ℝ := ‖1 - z ^ 2 * τ ^ 2‖ * ‖1 - z ^ 2 * conj τ ^ 2‖

lemma hadQ_nonneg (τ z : ℂ) : 0 ≤ hadQ τ z := by
  unfold hadQ; positivity

lemma hadQ_zero (z : ℂ) : hadQ 0 z = 1 := by
  simp [hadQ]

/-- The squared modulus of the partial products, from the product expansion and its conjugate. -/
lemma EvenHadamardData.tendsto_sq_norm {f : ℂ → ℂ} (D : EvenHadamardData f)
    (hreal : ∀ z, f (conj z) = conj (f z)) (z : ℂ) :
    Tendsto (fun n : ℕ ↦ ‖D.c‖ ^ 2 * ‖z‖ ^ (4 * D.m) * ∏ k ∈ Finset.range n, hadQ (D.τ k) z)
      atTop (𝓝 (‖f z‖ ^ 2)) := by
  have h := ((D.tendsto_prod z).norm).mul ((D.tendsto_prod_conj hreal z).norm)
  rw [← sq] at h
  refine h.congr fun n ↦ ?_
  simp only [norm_mul, norm_pow, norm_prod, Complex.norm_conj, hadQ, Finset.prod_mul_distrib]
  ring

/-- **The conjugate-pair parabola.**  `(‖z − σ‖ ‖z − conj σ‖)² = (a² + Y² + q²)² − 4 Y² q²`
with `a = Re z − Re σ`, `Y = Im z`, `q = Im σ`. -/
lemma sq_norm_sub_mul_norm_sub_conj (z σ : ℂ) :
    (‖z - σ‖ * ‖z - conj σ‖) ^ 2
      = ((z.re - σ.re) ^ 2 + z.im ^ 2 + σ.im ^ 2) ^ 2 - 4 * z.im ^ 2 * σ.im ^ 2 := by
  rw [mul_pow, Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
  simp only [Complex.sub_re, Complex.sub_im, Complex.conj_re, Complex.conj_im]
  ring

/-- **One conjugate pair grows under the upward shift.**  For `y = Im w > 0`, `δ > 0` and
`(Im σ)² < y² + δ²`, the pair modulus `‖z − σ‖ ‖z − conj σ‖` is strictly larger at `w + iδ`
than at `w − iδ`: the difference of squares is `8 y δ (y² + δ² + a² − q²)`. -/
lemma pair_lt {w σ : ℂ} {δ : ℝ} (hy : 0 < w.im) (hδ : 0 < δ)
    (hσ : σ.im ^ 2 < w.im ^ 2 + δ ^ 2) :
    ‖(w - I * δ) - σ‖ * ‖(w - I * δ) - conj σ‖ < ‖(w + I * δ) - σ‖ * ‖(w + I * δ) - conj σ‖ := by
  apply lt_of_pow_lt_pow_left₀ 2 (by positivity)
  rw [sq_norm_sub_mul_norm_sub_conj, sq_norm_sub_mul_norm_sub_conj]
  have hre1 : (w - I * δ).re = w.re := by simp
  have hre2 : (w + I * δ).re = w.re := by simp
  have him1 : (w - I * δ).im = w.im - δ := by simp
  have him2 : (w + I * δ).im = w.im + δ := by simp
  rw [hre1, hre2, him1, him2]
  set a := w.re - σ.re
  set q := σ.im
  set y := w.im
  have key : (a ^ 2 + (y + δ) ^ 2 + q ^ 2) ^ 2 - 4 * (y + δ) ^ 2 * q ^ 2
      - ((a ^ 2 + (y - δ) ^ 2 + q ^ 2) ^ 2 - 4 * (y - δ) ^ 2 * q ^ 2)
      = 8 * y * δ * (y ^ 2 + δ ^ 2 + a ^ 2 - q ^ 2) := by ring
  have hpos : 0 < 8 * y * δ * (y ^ 2 + δ ^ 2 + a ^ 2 - q ^ 2) := by
    have h1 : 0 < y ^ 2 + δ ^ 2 + a ^ 2 - q ^ 2 := by nlinarith [sq_nonneg a]
    positivity
  linarith

/-- `Q_τ` in terms of the zero `ρ = τ⁻¹`: two conjugate pairs, centred at `± Re ρ`. -/
lemma hadQ_eq {τ : ℂ} (hτ : τ ≠ 0) (z : ℂ) :
    hadQ τ z = ‖τ‖ ^ 4 * ((‖z - τ⁻¹‖ * ‖z - conj (τ⁻¹)‖)
      * (‖z - (-τ⁻¹)‖ * ‖z - conj (-τ⁻¹)‖)) := by
  have hc : conj τ ≠ 0 := (map_ne_zero _).mpr hτ
  have h1 : 1 - z ^ 2 * τ ^ 2 = -(τ ^ 2) * ((z - τ⁻¹) * (z - (-τ⁻¹))) := by
    field_simp
    ring
  have h2 : 1 - z ^ 2 * conj τ ^ 2 = -(conj τ ^ 2) * ((z - conj (τ⁻¹)) * (z - conj (-τ⁻¹))) := by
    rw [map_neg, map_inv₀]
    field_simp
    ring
  unfold hadQ
  rw [h1, h2]
  simp only [norm_mul, norm_neg, norm_pow, Complex.norm_conj]
  ring

/-- **Each nontrivial factor grows strictly under the upward shift.** -/
lemma hadQ_lt {τ w : ℂ} {δ : ℝ} (hτ : τ ≠ 0) (hy : 0 < w.im) (hδ : 0 < δ)
    (hρ : (τ⁻¹).im ^ 2 < w.im ^ 2 + δ ^ 2) : hadQ τ (w - I * δ) < hadQ τ (w + I * δ) := by
  rw [hadQ_eq hτ, hadQ_eq hτ]
  have hp1 := pair_lt (σ := τ⁻¹) hy hδ hρ
  have hp2 := pair_lt (σ := -τ⁻¹) hy hδ (by rwa [Complex.neg_im, neg_sq])
  have hτ4 : 0 < ‖τ‖ ^ 4 := by positivity
  exact mul_lt_mul_of_pos_left (mul_lt_mul'' hp1 hp2 (by positivity) (by positivity)) hτ4

/-- The upward shift moves away from the real axis: `‖w − iδ‖ < ‖w + iδ‖` for `Im w > 0`. -/
lemma norm_sub_lt_norm_add {w : ℂ} {δ : ℝ} (hy : 0 < w.im) (hδ : 0 < δ) :
    ‖w - I * δ‖ < ‖w + I * δ‖ := by
  apply lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _)
  rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
  simp only [Complex.sub_re, Complex.add_re, Complex.sub_im, Complex.add_im, Complex.mul_re,
    Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im]
  nlinarith [mul_pos hy hδ]

/-! ### The step lemma -/

/-- `max (max a 0 − d) 0 = max (a − d) 0` for `d ≥ 0`: strips compose additively in `Im²`. -/
lemma max_sub_max_zero {a d : ℝ} (hd : 0 ≤ d) : max (max a 0 - d) 0 = max (a - d) 0 := by
  rcases le_total a 0 with ha | ha
  · rw [max_eq_right ha, max_eq_right (by linarith), max_eq_right (by linarith)]
  · rw [max_eq_left ha]

namespace EvenHadamardData

variable {f : ℂ → ℂ} (D : EvenHadamardData f)
include D

/-- **The main inequality.**  For real `f` with even Hadamard data and zeros in `(Im z)² ≤ Δ2`,
not constant (`m ≠ 0` or some `τ k ≠ 0`), and `w` with `Im w > 0`, `Δ2 < (Im w)² + δ²`,
`f(w − iδ) ≠ 0`: `‖f(w − iδ)‖ < ‖f(w + iδ)‖`. -/
theorem norm_lt_norm (hreal : ∀ z, f (conj z) = conj (f z)) {Δ2 δ : ℝ} (hδ : 0 < δ)
    (hzeros : ∀ z, f z = 0 → z.im ^ 2 ≤ Δ2) {w : ℂ} (hy : 0 < w.im)
    (hΔ : Δ2 < w.im ^ 2 + δ ^ 2) (hne : f (w - I * δ) ≠ 0) (hnd : D.m ≠ 0 ∨ ∃ k, D.τ k ≠ 0) :
    ‖f (w - I * δ)‖ < ‖f (w + I * δ)‖ := by
  set zm := w - I * δ with hzm
  set zp := w + I * δ with hzp
  -- the squared-modulus partial products at `zp` (A) and `zm` (B)
  set X : ℝ := ‖D.c‖ ^ 2 * ‖zp‖ ^ (4 * D.m) with hX
  set Y : ℝ := ‖D.c‖ ^ 2 * ‖zm‖ ^ (4 * D.m) with hY
  set A : ℕ → ℝ := fun n ↦ X * ∏ k ∈ Finset.range n, hadQ (D.τ k) zp with hA
  set B : ℕ → ℝ := fun n ↦ Y * ∏ k ∈ Finset.range n, hadQ (D.τ k) zm with hB
  have hAlim : Tendsto A atTop (𝓝 (‖f zp‖ ^ 2)) := D.tendsto_sq_norm hreal zp
  have hBlim : Tendsto B atTop (𝓝 (‖f zm‖ ^ 2)) := D.tendsto_sq_norm hreal zm
  have hfm : 0 < ‖f zm‖ ^ 2 := by positivity
  have hBne : ∀ n, B n ≠ 0 := prod_ne_zero_of_tendsto hBlim hfm.ne'
  -- consequences of `B n ≠ 0`
  have hY0 : Y ≠ 0 := by
    have := hBne 0
    simpa [hB] using this
  have hQm : ∀ k, 0 < hadQ (D.τ k) zm := by
    intro k
    refine lt_of_le_of_ne (hadQ_nonneg _ _) (Ne.symm fun h0 ↦ hBne (k + 1) ?_)
    simp only [hB, Finset.prod_range_succ, h0, mul_zero]
  -- each factor grows (weakly), nontrivial ones strictly
  have hQlt : ∀ k, D.τ k ≠ 0 → hadQ (D.τ k) zm < hadQ (D.τ k) zp := by
    intro k hk
    have hz := hzeros _ (D.apply_inv_eq_zero hk)
    exact hadQ_lt hk hy hδ (lt_of_le_of_lt hz hΔ)
  have hQle : ∀ k, hadQ (D.τ k) zm ≤ hadQ (D.τ k) zp := by
    intro k
    by_cases hk : D.τ k = 0
    · rw [hk, hadQ_zero, hadQ_zero]
    · exact (hQlt k hk).le
  -- the ratio sequence
  set r : ℕ → ℝ := fun n ↦ A n / B n with hr
  have hr_succ : ∀ n, r (n + 1) = r n * (hadQ (D.τ n) zp / hadQ (D.τ n) zm) := by
    intro n
    simp only [hr, hA, hB, Finset.prod_range_succ]
    rw [← mul_assoc, ← mul_assoc, mul_div_mul_comm]
  have hratio_ge : ∀ n, 1 ≤ hadQ (D.τ n) zp / hadQ (D.τ n) zm := fun n ↦
    (one_le_div (hQm n)).mpr (hQle n)
  have hr0 : 1 ≤ r 0 := by
    have hYpos : 0 < Y := lt_of_le_of_ne (by positivity) (Ne.symm hY0)
    simp only [hr, hA, hB, Finset.range_zero, Finset.prod_empty, mul_one]
    rw [one_le_div hYpos]
    have hn : ‖zm‖ ≤ ‖zp‖ := (norm_sub_lt_norm_add hy hδ).le
    have := pow_le_pow_left₀ (norm_nonneg zm) hn (4 * D.m)
    simp only [hX, hY]
    gcongr
  have hr_pos : ∀ n, 0 < r n := by
    intro n
    induction n with
    | zero => linarith
    | succ n ih =>
      rw [hr_succ]
      exact mul_pos ih (lt_of_lt_of_le one_pos (hratio_ge n))
  have hmono : Monotone r := by
    refine monotone_nat_of_le_succ fun n ↦ ?_
    rw [hr_succ]
    exact le_mul_of_one_le_right (hr_pos n).le (hratio_ge n)
  have hrlim : Tendsto r atTop (𝓝 (‖f zp‖ ^ 2 / ‖f zm‖ ^ 2)) := hAlim.div hBlim hfm.ne'
  have hle_lim : ∀ n, r n ≤ ‖f zp‖ ^ 2 / ‖f zm‖ ^ 2 := fun n ↦ hmono.ge_of_tendsto hrlim n
  -- some term of the ratio sequence is strictly above `1`
  have hstrict : ∃ n, 1 < r n := by
    rcases hnd with hm | ⟨k, hk⟩
    · refine ⟨0, ?_⟩
      have hYpos : 0 < Y := lt_of_le_of_ne (by positivity) (Ne.symm hY0)
      simp only [hr, hA, hB, Finset.range_zero, Finset.prod_empty, mul_one]
      rw [one_lt_div hYpos]
      have hc : 0 < ‖D.c‖ ^ 2 := by
        rcases eq_or_ne ‖D.c‖ 0 with h | h
        · exfalso; apply hY0; simp [hY, h]
        · positivity
      have hzm0 : ‖zm‖ ≠ 0 := by
        intro h
        apply hY0
        simp [hY, h, hm]
      have hn := norm_sub_lt_norm_add hy hδ
      have h4 : ‖zm‖ ^ (4 * D.m) < ‖zp‖ ^ (4 * D.m) :=
        pow_lt_pow_left₀ hn (norm_nonneg _) (by omega)
      simp only [hX, hY]
      exact mul_lt_mul_of_pos_left h4 hc
    · refine ⟨k + 1, ?_⟩
      rw [hr_succ]
      have h1 : 1 ≤ r k := le_trans hr0 (hmono (Nat.zero_le k))
      have h2 : 1 < hadQ (D.τ k) zp / hadQ (D.τ k) zm :=
        (one_lt_div (hQm k)).mpr (hQlt k hk)
      nlinarith
  obtain ⟨n, hn⟩ := hstrict
  have hlim1 : 1 < ‖f zp‖ ^ 2 / ‖f zm‖ ^ 2 := lt_of_lt_of_le hn (hle_lim n)
  rw [one_lt_div hfm] at hlim1
  exact lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) hlim1

/-- **The discrete de Bruijn step (memo section 2.2).**  If `f` is real, carries even Hadamard
data, and all zeros of `f` satisfy `(Im z)² ≤ Δ2`, then for `δ > 0` every zero `w` of
`T_δ f = shiftAvg δ f` satisfies `(Im w)² ≤ max (Δ2 − δ²) 0`. -/
theorem shiftAvg_zero_im_sq_le (hreal : ∀ z, f (conj z) = conj (f z)) {Δ2 δ : ℝ} (hδ : 0 < δ)
    (hzeros : ∀ z, f z = 0 → z.im ^ 2 ≤ Δ2) {w : ℂ} (hw : shiftAvg δ f w = 0) :
    w.im ^ 2 ≤ max (Δ2 - δ ^ 2) 0 := by
  by_contra hlt
  push Not at hlt
  have h1 : Δ2 - δ ^ 2 < w.im ^ 2 := lt_of_le_of_lt (le_max_left _ _) hlt
  have h2 : 0 < w.im ^ 2 := lt_of_le_of_lt (le_max_right _ _) hlt
  -- the upper half-plane case
  have key : ∀ v : ℂ, 0 < v.im → Δ2 < v.im ^ 2 + δ ^ 2 → shiftAvg δ f v ≠ 0 := by
    intro v hv hΔ hsum
    unfold shiftAvg at hsum
    have hsum' : f (v + I * δ) = -f (v - I * δ) := by linear_combination (2 : ℂ) * hsum
    by_cases hm : f (v - I * δ) = 0
    · have hp : f (v + I * δ) = 0 := by rw [hsum', hm, neg_zero]
      have hz := hzeros _ hp
      have him : (v + I * δ).im = v.im + δ := by simp
      rw [him] at hz
      nlinarith [mul_pos hv hδ]
    · by_cases hdeg : D.m = 0 ∧ ∀ k, D.τ k = 0
      · have hc1 := D.eq_const hdeg.1 hdeg.2 (v + I * δ)
        have hc2 := D.eq_const hdeg.1 hdeg.2 (v - I * δ)
        rw [hc1, hc2] at hsum'
        apply hm
        rw [hc2]
        linear_combination hsum' / 2
      · have hnd : D.m ≠ 0 ∨ ∃ k, D.τ k ≠ 0 := by
          by_contra h
          push Not at h
          exact hdeg ⟨h.1, h.2⟩
        have hlt' := D.norm_lt_norm hreal hδ hzeros hv hΔ hm hnd
        rw [hsum', norm_neg] at hlt'
        exact lt_irrefl _ hlt'
  have hne : w.im ≠ 0 := by
    intro h
    rw [h] at h2
    norm_num at h2
  rcases lt_or_gt_of_ne hne with hneg | hpos
  · -- lower half-plane: reflect through the origin (`T_δ f` is even)
    have hw' : shiftAvg δ f (-w) = 0 := by rw [shiftAvg_neg D.even]; exact hw
    refine key (-w) (by rw [Complex.neg_im]; linarith) ?_ hw'
    rw [Complex.neg_im, neg_sq]
    linarith
  · exact key w hpos (by linarith) hw


end EvenHadamardData

/-- **Iterated step.**  Let `F 0, F 1, …` satisfy `F (k+1) = T_δ (F k)` with `δ > 0`, each `F k`
real and carrying even Hadamard data, and let the zeros of `F 0` satisfy `(Im z)² ≤ Δ2`.  Then the
zeros of `F N` satisfy `(Im z)² ≤ max (Δ2 − N δ²) 0`. -/
theorem zero_im_sq_le_of_shiftAvg_iterate {F : ℕ → ℂ → ℂ} {δ : ℝ} (hδ : 0 < δ)
    (hsucc : ∀ k, F (k + 1) = shiftAvg δ (F k))
    (hdata : ∀ k, Nonempty (EvenHadamardData (F k)))
    (hreal : ∀ k z, F k (conj z) = conj (F k z))
    {Δ2 : ℝ} (h0 : ∀ z, F 0 z = 0 → z.im ^ 2 ≤ Δ2) :
    ∀ N : ℕ, ∀ z, F N z = 0 → z.im ^ 2 ≤ max (Δ2 - N * δ ^ 2) 0 := by
  intro N
  induction N with
  | zero =>
    intro z hz
    simp only [Nat.cast_zero, zero_mul, sub_zero]
    exact le_max_of_le_left (h0 z hz)
  | succ N ih =>
    intro z hz
    obtain ⟨D⟩ := hdata N
    rw [hsucc] at hz
    have h := D.shiftAvg_zero_im_sq_le (hreal N) hδ ih hz
    rw [max_sub_max_zero (sq_nonneg δ)] at h
    calc z.im ^ 2 ≤ max (Δ2 - N * δ ^ 2 - δ ^ 2) 0 := h
      _ = max (Δ2 - ((N + 1 : ℕ) : ℝ) * δ ^ 2) 0 := by push_cast; ring_nf

end DBN
end -- Solutions.DBNPort.DBNStep

section -- Solutions.DBNPort.DBNHurwitz
/-
Provenance: ported from DrMurphyIsIn/qrh-debruijn-newman
(https://github.com/DrMurphyIsIn/qrh-debruijn-newman),
commit b96cb435c739ef83a541b92e5f9cb53793bb0db7, file lean/dbn/DBNHurwitz.lean,
which copies it byte-identically from DrMurphyIsIn/Arda (https://github.com/DrMurphyIsIn/Arda),
commit 9d224adfad0b78708dbcc4ab67d451e4b4bda859, file telperion/examples/dbn/lean/DBNHurwitz.lean.
Author: Peter W. Murphy.
Licensed under the Apache License, Version 2.0 (https://www.apache.org/licenses/LICENSE-2.0);
see LICENSE and NOTICE in this repository.

Modified in this repository (Apache-2.0, section 4(b)): build options added.
No statement of a kept declaration was changed. The original header below is kept verbatim; it may
mention declarations or files that this port does not include.
-/
/-
  DBNHurwitz -- Hurwitz's theorem on zeros of locally uniform limits, in the maximum-modulus
  form (Route C / C3, obligation L2e of telperion/docs/DESIGN_RH_dbn_debruijn_real_zeros_2026-09-22.md
  section 2.4 "Closure").

  Mathlib at the pinned rev has no Hurwitz theorem, no Rouche and no argument principle (memo
  section 3.1, "Absent").  None of them is needed: the closure step only asks that a zero of the
  limit `f` inside an open set `U` on which every approximant is zero-free cannot exist, and that
  follows from the maximum principle applied to `1 / F i` on a small disk:

    * `f` is entire and not identically zero, so its zero `w` is isolated (identity theorem);
    * pick a closed disk around `w`, inside `U`, whose boundary circle avoids the zeros of `f`,
      so `‖f‖ ≥ m > 0` there (compactness of the circle);
    * for `i` far along the filter, `‖F i - f‖ < m/2` on the disk, so `‖F i‖ > m/2` on the circle,
      and `F i` is zero-free on the disk (it lies in `U`); the maximum principle for
      `1 / F i` (`Complex.norm_le_of_forall_mem_frontier_norm_le`) gives `‖F i w‖ ≥ m/2`;
    * but `‖F i w‖ = ‖F i w - f w‖ < m/2`.  Contradiction.

  This is pure complex analysis: it mentions neither `Φ` nor `H_t` and imports only Mathlib.
  The consumer is the heat-flow closure step (`DBNHeatApprox.lean`), where `F N = G t N` are the
  de Bruijn approximants and `f = H t`.

  SCOPE.  Nothing here proves RH, de Bruijn's theorem, or anything about the zeros of `H_t`.
  conjecture1_proved = False.
-/

set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000

open Complex Metric Filter Topology Set

namespace DBN

/-- **Hurwitz's theorem, zero-free form (maximum-modulus proof).**  Let `F i → f` locally
uniformly on an open set `U` along a nontrivial filter `p`, where eventually each `F i` is
complex-differentiable on `U` and has no zero in `U`.  If `f` is entire and not identically zero,
then `f` has no zero in `U`. -/
theorem hurwitz_ne_zero {ι : Type*} {p : Filter ι} [p.NeBot] {F : ι → ℂ → ℂ} {f : ℂ → ℂ}
    {U : Set ℂ} (hU : IsOpen U)
    (hF : ∀ᶠ i in p, DifferentiableOn ℂ (F i) U ∧ ∀ z ∈ U, F i z ≠ 0)
    (hf : Differentiable ℂ f) (hconv : TendstoLocallyUniformlyOn F f p U)
    (hf0 : ∃ z, f z ≠ 0) {w : ℂ} (hw : w ∈ U) : f w ≠ 0 := by
  intro hfw
  -- Step 1: the zero `w` of the entire, not identically zero, function `f` is isolated.
  have hiso : ∀ᶠ z in 𝓝[≠] w, f z ≠ 0 := by
    rcases (hf.analyticAt w).eventually_eq_zero_or_eventually_ne_zero with h | h
    · exfalso
      obtain ⟨z₀, hz₀⟩ := hf0
      have hEq := (hf.differentiableOn.analyticOnNhd isOpen_univ).eqOn_zero_of_preconnected_of_eventuallyEq_zero
        isPreconnected_univ (mem_univ w) h
      exact hz₀ (hEq (mem_univ z₀))
    · exact h
  -- Step 2: a radius `r` with `closedBall w r ⊆ U` and `f ≠ 0` on the circle `sphere w r`.
  obtain ⟨r₀, hr₀, hr₀U⟩ := Metric.isOpen_iff.mp hU w hw
  obtain ⟨r₁, hr₁, hr₁f⟩ := Metric.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp hiso)
  set r : ℝ := min r₀ r₁ / 2 with hr_def
  have hr : 0 < r := by positivity
  have hrr₀ : r < r₀ := by
    have := min_le_left r₀ r₁
    rw [hr_def]; linarith
  have hrr₁ : r < r₁ := by
    have := min_le_right r₀ r₁
    rw [hr_def]; linarith
  have hball : closedBall w r ⊆ U := (closedBall_subset_ball hrr₀).trans hr₀U
  have hsph : ∀ z ∈ sphere w r, f z ≠ 0 := by
    intro z hz
    have hd : dist z w = r := mem_sphere.mp hz
    refine hr₁f (by rw [hd]; exact hrr₁) ?_
    intro hzw
    rw [hzw, dist_self] at hd
    exact hr.ne' hd.symm
  -- Step 3: `‖f‖` attains a positive minimum `m` on the circle.
  obtain ⟨z₁, hz₁, hmin⟩ := (isCompact_sphere w r).exists_isMinOn
    (NormedSpace.sphere_nonempty.mpr hr.le) (continuous_norm.comp hf.continuous).continuousOn
  set m : ℝ := ‖f z₁‖ with hm_def
  have hm : 0 < m := norm_pos_iff.mpr (hsph z₁ hz₁)
  -- Step 4: uniform convergence on the closed disk; pick a good index `i`.
  have hunif : TendstoUniformlyOn F f p (closedBall w r) :=
    (tendstoLocallyUniformlyOn_iff_forall_isCompact hU).mp hconv _ hball (isCompact_closedBall w r)
  rw [Metric.tendstoUniformlyOn_iff] at hunif
  obtain ⟨i, hi_close, hi_d, hi_ne⟩ := ((hunif (m / 2) (half_pos hm)).and hF).exists
  -- Step 5: on the circle `‖F i‖ > m/2`, so `‖(F i)⁻¹‖ ≤ 2/m`.
  have hbound : ∀ z ∈ frontier (ball w r), ‖(fun z ↦ (F i z)⁻¹) z‖ ≤ 2 / m := by
    intro z hz
    rw [frontier_ball w hr.ne'] at hz
    have h1 : m ≤ ‖f z‖ := hmin hz
    have h2 : dist (f z) (F i z) < m / 2 := hi_close z (sphere_subset_closedBall hz)
    rw [dist_eq_norm] at h2
    have h3 : m / 2 < ‖F i z‖ := by
      have := norm_sub_norm_le (f z) (F i z)
      linarith
    show ‖(F i z)⁻¹‖ ≤ 2 / m
    rw [norm_inv]
    have h4 : (0 : ℝ) < m / 2 := half_pos hm
    calc ‖F i z‖⁻¹ ≤ (m / 2)⁻¹ := inv_anti₀ h4 h3.le
      _ = 2 / m := by rw [inv_div]
  -- Step 6: maximum principle for `(F i)⁻¹` on the disk gives `‖(F i w)⁻¹‖ ≤ 2/m`.
  have hdiff : DiffContOnCl ℂ (fun z ↦ (F i z)⁻¹) (ball w r) := by
    apply DifferentiableOn.diffContOnCl
    rw [closure_ball w hr.ne']
    exact (hi_d.mono hball).inv fun z hz ↦ hi_ne z (hball hz)
  have hw_le : ‖(fun z ↦ (F i z)⁻¹) w‖ ≤ 2 / m :=
    Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball hdiff hbound
      (by rw [closure_ball w hr.ne']; exact mem_closedBall_self hr.le)
  -- Step 7: but `‖F i w‖ = ‖F i w - f w‖ < m/2`, so `‖(F i w)⁻¹‖ > 2/m`.
  have hw_close : dist (f w) (F i w) < m / 2 := hi_close w (mem_closedBall_self hr.le)
  rw [hfw, dist_comm, dist_zero_right] at hw_close
  have hFw : 0 < ‖F i w‖ := norm_pos_iff.mpr (hi_ne w hw)
  have : 2 / m < ‖(F i w)⁻¹‖ := by
    rw [norm_inv]
    calc 2 / m = (m / 2)⁻¹ := by rw [inv_div]
      _ < ‖F i w‖⁻¹ := inv_strictAnti₀ hFw hw_close
  exact absurd hw_le (not_le.mpr this)

/-- **Hurwitz's theorem for entire approximants.**  Locally uniform convergence on all of `ℂ`
of entire functions `F i`, eventually zero-free on the open set `U`, to an entire `f` that is not
identically zero: `f` is zero-free on `U`. -/
theorem hurwitz_ne_zero_of_entire {ι : Type*} {p : Filter ι} [p.NeBot] {F : ι → ℂ → ℂ}
    {f : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U) (hFd : ∀ i, Differentiable ℂ (F i))
    (hFne : ∀ᶠ i in p, ∀ z ∈ U, F i z ≠ 0) (hf : Differentiable ℂ f)
    (hconv : TendstoLocallyUniformly F f p) (hf0 : ∃ z, f z ≠ 0) {w : ℂ} (hw : w ∈ U) :
    f w ≠ 0 :=
  hurwitz_ne_zero hU (hFne.mono fun i hi ↦ ⟨(hFd i).differentiableOn, hi⟩) hf
    (hconv.tendstoLocallyUniformlyOn) hf0 hw

end DBN
end -- Solutions.DBNPort.DBNHurwitz

section -- Solutions.DBNPort.DBNHeatApprox
/-
Provenance: ported from DrMurphyIsIn/qrh-debruijn-newman
(https://github.com/DrMurphyIsIn/qrh-debruijn-newman),
commit b96cb435c739ef83a541b92e5f9cb53793bb0db7, file lean/dbn/DBNHeatApprox.lean,
which copies it byte-identically from DrMurphyIsIn/Arda (https://github.com/DrMurphyIsIn/Arda),
commit 9d224adfad0b78708dbcc4ab67d451e4b4bda859, file telperion/examples/dbn/lean/DBNHeatApprox.lean.
Author: Peter W. Murphy.
Licensed under the Apache License, Version 2.0 (https://www.apache.org/licenses/LICENSE-2.0);
see LICENSE and NOTICE in this repository.

Modified in this repository (Apache-2.0, section 4(b)): import paths renamed; build options added;
the unused base-time-0 approximants `GδIntegrand`, `Gδ`, `G` and 30 further declarations about them
removed.
No statement of a kept declaration was changed. The original header below is kept verbatim; it may
mention declarations or files that this port does not include.
-/
/-
  DBNHeatApprox -- the de Bruijn approximants of the heat flow `H_t` (Route C / C3, obligations
  L2a-L2d of telperion/docs/DESIGN_RH_dbn_debruijn_real_zeros_2026-09-22.md, sections 2.2-2.4),
  plus the Hurwitz transfer of "zero-free off the real axis" from the approximants to `H_t`.

  The approximants (memo section 2.2):

    Gδ δ N z := ∫_0^∞ cosh(δu)^N Φ(u) cos(zu) du,          G t N := Gδ (√(2t/N)) N,

  i.e. the heat kernel `e^{tu²}` is replaced by `cosh(u √(2t/N))^N`.  This is the
  vertical-shift-average discretisation, NOT the `(1 + tu²/N)^N` (`1 − ε D²`) one, which only
  preserves a zero strip and does not contract it (memo section 2.3, recorded footgun).

  What IS proved here (axiom-clean, see AxiomGuardDBN.lean):
    * L2a: every `Gδ δ N` integrand is integrable (`integrableOn_GδIntegrand`); `Gδ δ N` is
      entire (`differentiable_Gδ`), even (`Gδ_neg`), real (`Gδ_conj`, `Gδ_ofReal_im`), with the
      growth bound `‖Gδ δ N z‖ ≤ ∫_0^∞ cosh(δu)^N |Φ(u)| e^{|Im z| u} du` (`norm_Gδ_le`), which for
      `G t N` is dominated uniformly in `N` by `∫_0^∞ e^{tu²} |Φ(u)| e^{|Im z| u} du`
      (`norm_G_le`, `t ≥ 0`), and the explicit order bound
      `‖Gδ δ N z‖ ≤ (ΦBoundConst/π) exp((2/3)((9 + N|δ| + ‖z‖)/2)^{3/2})`
      (`norm_Gδ_le_exp_rpow_norm`): every approximant has order `≤ 3/2 < 2`, the growth input
      the Hadamard factorisation (L3) needs;
    * L2b: the shift identity `Gδ δ (N+1) = T_δ (Gδ δ N)` (`Gδ_succ`, `T_δ = DBN.shiftAvg δ`)
      and hence `Gδ δ N = T_δ^N (H 0)` (`Gδ_eq_iterate`);
    * L2c: `1 + x²/2 ≤ cosh x`, `cosh(u√(2t/N))^N → e^{tu²}` (squeeze against
      `(1 + tu²/N)^N`), and `G t N → H t` uniformly on every horizontal strip
      `|Im z| ≤ R` (`tendstoUniformlyOn_G`), hence locally uniformly on `ℂ`
      (`tendstoLocallyUniformly_G`), for every `t ≥ 0`;
    * L2d: `Φ(u) > 0` for every real `u` (`Φ_pos`), so `H t 0 > 0` and `Gδ δ N 0 > 0`
      (`H_zero_re_pos`, `Gδ_zero_re_pos`): the heat flow and the approximants are not identically
      zero.  (This replaces the memo's Fourier-uniqueness route to `H_t ≢ 0`: positivity of `Φ`
      at the single point `z = 0` suffices and needs no zeta input.)
    * Hurwitz transfer (`H_ne_zero_of_approx`): for `t ≥ 0`, if eventually every `G t N` has no
      zero off the real axis, then neither has `H t` (via `DBNHurwitz.hurwitz_ne_zero_of_entire`).

  What is NOT here: that the approximants `G t N` have only real zeros (that needs the zero strip
  of `H_0`, obligation L1, and the Hadamard factorisation, obligation L3, fed into the step lemma of
  `DBNStep.lean`); de Bruijn's theorem itself (registry node `RH.dbn_debruijn_real_zeros`, NOT
  stated here).  Nothing here proves RH.  conjecture1_proved = False.
-/

set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000

open Real MeasureTheory Set Filter Topology ComplexConjugate

namespace DBN

/-! ### Elementary bounds -/

/-- `‖cos w‖ ≤ exp |Im w|`. -/
lemma norm_cos_le_exp_abs_im (w : ℂ) : ‖Complex.cos w‖ ≤ Real.exp |w.im| := by
  have h1 : ‖Complex.exp (w * Complex.I)‖ ≤ Real.exp |w.im| := by
    rw [Complex.norm_exp]
    apply Real.exp_le_exp.mpr
    simp only [Complex.mul_re, Complex.I_re, mul_zero, Complex.I_im, mul_one, zero_sub]
    linarith [neg_abs_le w.im, le_abs_self w.im]
  have h2 : ‖Complex.exp (-w * Complex.I)‖ ≤ Real.exp |w.im| := by
    rw [Complex.norm_exp]
    apply Real.exp_le_exp.mpr
    simp only [Complex.mul_re, Complex.neg_re, Complex.I_re, mul_zero, Complex.neg_im,
      Complex.I_im, mul_one, zero_sub, neg_neg]
    linarith [neg_abs_le w.im, le_abs_self w.im]
  calc ‖Complex.cos w‖
      = ‖(Complex.exp (w * Complex.I) + Complex.exp (-w * Complex.I)) / 2‖ := rfl
    _ = ‖Complex.exp (w * Complex.I) + Complex.exp (-w * Complex.I)‖ / 2 := by
        rw [norm_div, Complex.norm_two]
    _ ≤ (Real.exp |w.im| + Real.exp |w.im|) / 2 := by
        gcongr
        exact (norm_add_le _ _).trans (add_le_add h1 h2)
    _ = Real.exp |w.im| := by ring

/-- `‖cos(z u)‖ ≤ exp(|Im z| u)` for `u ≥ 0`. -/
lemma norm_cos_mul_le {u : ℝ} (hu : 0 ≤ u) (z : ℂ) :
    ‖Complex.cos (z * u)‖ ≤ Real.exp (|z.im| * u) := by
  refine (norm_cos_le_exp_abs_im _).trans (le_of_eq ?_)
  have him : (z * (u : ℂ)).im = z.im * u := by simp
  rw [him, abs_mul, abs_of_nonneg hu]

/-- `1 + x²/2 ≤ cosh x` (the first two terms of the cosh series). -/
lemma one_add_sq_div_two_le_cosh (x : ℝ) : 1 + x ^ 2 / 2 ≤ Real.cosh x := by
  have h := sum_le_hasSum (Finset.range 2)
    (fun n _ ↦ div_nonneg (by rw [pow_mul]; positivity) (by positivity)) (Real.hasSum_cosh x)
  simpa [Finset.sum_range_succ] using h

/-- `cosh(δu)^N ≤ exp(N δ² u² / 2)` (from `cosh x ≤ exp(x²/2)`). -/
lemma cosh_pow_le_exp (δ u : ℝ) (N : ℕ) :
    Real.cosh (δ * u) ^ N ≤ Real.exp (N * δ ^ 2 / 2 * u ^ 2) := by
  calc Real.cosh (δ * u) ^ N ≤ Real.exp ((δ * u) ^ 2 / 2) ^ N :=
        pow_le_pow_left₀ (Real.cosh_pos _).le (Real.cosh_le_exp_half_sq _) N
    _ = Real.exp (N * δ ^ 2 / 2 * u ^ 2) := by
        rw [← Real.exp_nat_mul]; congr 1; ring

/-- Integrability of `exp(a u² + b u) |Φ(u)|` on `(0, ∞)` (the island's universal majorant). -/
lemma integrableOn_exp_mul_abs_Φ (a b : ℝ) :
    IntegrableOn (fun u : ℝ ↦ Real.exp (a * u ^ 2 + b * u) * |Φ u|) (Ioi 0) := by
  have hg := (integrableOn_exp_quad_mul_exp_neg_exp a (b + 9)).const_mul ΦBoundConst
  have hcont : Continuous (fun u : ℝ ↦ Real.exp (a * u ^ 2 + b * u) * |Φ u|) := by fun_prop
  refine hg.mono' hcont.aestronglyMeasurable ?_
  rw [ae_restrict_iff' measurableSet_Ioi]
  refine Eventually.of_forall fun u hu ↦ ?_
  have hΦ := abs_Φ_le (le_of_lt hu)
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  calc Real.exp (a * u ^ 2 + b * u) * |Φ u|
      ≤ Real.exp (a * u ^ 2 + b * u)
          * (ΦBoundConst * (Real.exp (9 * u) * Real.exp (-(π / 2) * Real.exp (4 * u)))) := by
        gcongr
    _ = ΦBoundConst * (Real.exp (a * u ^ 2 + (b + 9) * u)
          * Real.exp (-(π / 2) * Real.exp (4 * u))) := by
        have e : Real.exp (a * u ^ 2 + (b + 9) * u)
            = Real.exp (a * u ^ 2 + b * u) * Real.exp (9 * u) := by
          rw [← Real.exp_add]; ring_nf
        rw [e]
        ring

/-! ### L2a: the approximants `Gδ δ N` and `G t N` -/


/-! ### L2b: the shift identity `Gδ δ (N+1) = T_δ (Gδ δ N)` -/


/-! ### L2a: an explicit order bound (`≤ 3/2`) for the approximants -/

/-- `cosh x ≤ exp |x|`. -/
lemma cosh_le_exp_abs (x : ℝ) : Real.cosh x ≤ Real.exp |x| := by
  rw [Real.cosh_eq]
  have h1 : Real.exp x ≤ Real.exp |x| := Real.exp_le_exp.mpr (le_abs_self x)
  have h2 : Real.exp (-x) ≤ Real.exp |x| := Real.exp_le_exp.mpr (neg_le_abs x)
  linarith

/-- Young's inequality in the form used for the order bound:
`A u ≤ (2/3) (A/2)^{3/2} + (8/3) u³` for `A, u ≥ 0`. -/
lemma mul_le_rpow_add_cube {A u : ℝ} (hA : 0 ≤ A) (hu : 0 ≤ u) :
    A * u ≤ 2 / 3 * (A / 2) ^ (3 / 2 : ℝ) + 8 / 3 * u ^ 3 := by
  have hpq : (3 / 2 : ℝ).HolderConjugate 3 :=
    (Real.holderConjugate_iff_eq_conjExponent (by norm_num)).mpr (by norm_num)
  have h := Real.young_inequality_of_nonneg (by positivity : 0 ≤ A / 2)
    (by positivity : 0 ≤ 2 * u) hpq
  have h3 : (2 * u) ^ (3 : ℝ) = (2 * u) ^ 3 := by
    rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  rw [h3] at h
  calc A * u = A / 2 * (2 * u) := by ring
    _ ≤ (A / 2) ^ (3 / 2 : ℝ) / (3 / 2) + (2 * u) ^ 3 / 3 := h
    _ = 2 / 3 * (A / 2) ^ (3 / 2 : ℝ) + 8 / 3 * u ^ 3 := by ring


/-! ### L2c: convergence of the kernels and of the approximants -/

/-- For `t ≥ 0`: `cosh(√(2t/N) u)^N ≤ exp(t u²)` (for every `N`, including `N = 0`). -/
lemma cosh_sqrt_pow_le {t : ℝ} (ht : 0 ≤ t) (N : ℕ) (u : ℝ) :
    Real.cosh (Real.sqrt (2 * t / N) * u) ^ N ≤ Real.exp (t * u ^ 2) := by
  rcases Nat.eq_zero_or_pos N with hN | hN
  · subst hN
    simp only [pow_zero]
    exact Real.one_le_exp (by positivity)
  · refine (cosh_pow_le_exp _ u N).trans (le_of_eq ?_)
    have hN' : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
    rw [Real.sq_sqrt (by positivity)]
    congr 1
    field_simp

/-- For `t ≥ 0`: `(1 + t u²/N)^N ≤ cosh(√(2t/N) u)^N` (from `1 + x²/2 ≤ cosh x`). -/
lemma one_add_div_pow_le_cosh_sqrt_pow {t : ℝ} (ht : 0 ≤ t) (N : ℕ) (u : ℝ) :
    (1 + t * u ^ 2 / N) ^ N ≤ Real.cosh (Real.sqrt (2 * t / N) * u) ^ N := by
  rcases Nat.eq_zero_or_pos N with hN | hN
  · subst hN
    simp
  · apply pow_le_pow_left₀ (by positivity)
    refine le_trans (le_of_eq ?_) (one_add_sq_div_two_le_cosh _)
    have hN' : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    field_simp

/-- **L2c: the kernels converge**: `cosh(√(2t/N) u)^N → e^{tu²}` for `t ≥ 0`. -/
theorem tendsto_cosh_sqrt_pow {t : ℝ} (ht : 0 ≤ t) (u : ℝ) :
    Tendsto (fun N : ℕ ↦ Real.cosh (Real.sqrt (2 * t / N) * u) ^ N) atTop
      (𝓝 (Real.exp (t * u ^ 2))) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le (Real.tendsto_one_add_div_pow_exp (t * u ^ 2))
    tendsto_const_nhds (fun N ↦ one_add_div_pow_le_cosh_sqrt_pow ht N u)
    (fun N ↦ cosh_sqrt_pow_le ht N u)


/-! ### L2d: positivity of `Φ`; `H t` and `Gδ δ N` are not identically zero -/

/-- The terms of the `Φ` series are positive for `u ≥ 0`
(`2π²n⁴e^{9u} − 3πn²e^{5u} = πn²e^{5u}(2πn²e^{4u} − 3)` and `2π > 3`). -/
lemma Φ_term_pos {u : ℝ} (hu : 0 ≤ u) (n : ℕ+) :
    0 < (2 * π ^ 2 * (n : ℝ) ^ 4 * Real.exp (9 * u) - 3 * π * (n : ℝ) ^ 2 * Real.exp (5 * u))
      * Real.exp (-π * (n : ℝ) ^ 2 * Real.exp (4 * u)) := by
  apply mul_pos _ (Real.exp_pos _)
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr n.pos
  have hn2 : (1 : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith
  have he : Real.exp (9 * u) = Real.exp (4 * u) * Real.exp (5 * u) := by
    rw [← Real.exp_add]; ring_nf
  have h4 : 1 ≤ Real.exp (4 * u) := Real.one_le_exp (by linarith)
  have hπ : 3 < π := Real.pi_gt_three
  have hprod : 1 ≤ (n : ℝ) ^ 2 * Real.exp (4 * u) := by nlinarith
  have key : 0 < 2 * π * ((n : ℝ) ^ 2 * Real.exp (4 * u)) - 3 := by nlinarith
  have hfac : 2 * π ^ 2 * (n : ℝ) ^ 4 * Real.exp (9 * u) - 3 * π * (n : ℝ) ^ 2 * Real.exp (5 * u)
      = (π * (n : ℝ) ^ 2 * Real.exp (5 * u)) * (2 * π * ((n : ℝ) ^ 2 * Real.exp (4 * u)) - 3) := by
    rw [he]; ring
  rw [hfac]
  have : 0 < π * (n : ℝ) ^ 2 * Real.exp (5 * u) := by positivity
  positivity

/-- **`Φ` is positive** on all of `ℝ` (termwise for `u ≥ 0`, then by evenness). -/
theorem Φ_pos (u : ℝ) : 0 < Φ u := by
  wlog hu : 0 ≤ u generalizing u
  · rw [← Φ_neg]
    exact this (-u) (by linarith)
  unfold Φ
  exact (summable_Φ_term u).tsum_pos (fun n ↦ (Φ_term_pos hu n).le) 1 (Φ_term_pos hu 1)

/-- Positivity of a real weighted `Φ`-integral. -/
lemma setIntegral_weight_mul_Φ_pos {w : ℝ → ℝ} (hwpos : ∀ u, 0 < w u)
    (hint : IntegrableOn (fun u ↦ w u * Φ u) (Ioi 0)) :
    0 < ∫ u in Ioi (0 : ℝ), w u * Φ u := by
  rw [setIntegral_pos_iff_support_of_nonneg_ae
    (Eventually.of_forall fun u ↦ (mul_pos (hwpos u) (Φ_pos u)).le) hint]
  have hsupp : Function.support (fun u ↦ w u * Φ u) = univ := by
    ext u
    simp only [Function.mem_support, mem_univ, iff_true]
    exact (mul_pos (hwpos u) (Φ_pos u)).ne'
  rw [hsupp, univ_inter, Real.volume_Ioi]
  exact ENNReal.zero_lt_top

/-- **L2d: `H t 0 > 0`**, so `H t` is not identically zero (every real `t`). -/
theorem H_zero_re_pos (t : ℝ) : 0 < (H t 0).re := by
  have h0 : H t 0 = ((∫ u in Ioi (0 : ℝ), Real.exp (t * u ^ 2) * Φ u : ℝ) : ℂ) := by
    have := H_ofReal t 0
    simp only [Complex.ofReal_zero, zero_mul, Real.cos_zero, mul_one] at this
    exact this
  rw [h0, Complex.ofReal_re]
  refine setIntegral_weight_mul_Φ_pos (fun u ↦ Real.exp_pos _) ?_
  refine (integrableOn_exp_mul_abs_Φ t 0).congr_fun (fun u _ ↦ ?_) measurableSet_Ioi
  dsimp only
  rw [abs_of_pos (Φ_pos u), zero_mul, add_zero]

theorem H_zero_ne_zero (t : ℝ) : H t 0 ≠ 0 := by
  intro h
  have := H_zero_re_pos t
  rw [h, Complex.zero_re] at this
  exact lt_irrefl _ this


/-! ### The Hurwitz transfer to `H t` -/


end DBN
end -- Solutions.DBNPort.DBNHeatApprox

section -- Solutions.DBNPort.DBNHadamardCount
/-
Provenance: ported from DrMurphyIsIn/qrh-debruijn-newman
(https://github.com/DrMurphyIsIn/qrh-debruijn-newman),
commit b96cb435c739ef83a541b92e5f9cb53793bb0db7, file lean/dbn/DBNHadamardCount.lean,
which copies it byte-identically from DrMurphyIsIn/Arda (https://github.com/DrMurphyIsIn/Arda),
commit 9d224adfad0b78708dbcc4ab67d451e4b4bda859, file telperion/examples/dbn/lean/DBNHadamardCount.lean.
Author: Peter W. Murphy.
Licensed under the Apache License, Version 2.0 (https://www.apache.org/licenses/LICENSE-2.0);
see LICENSE and NOTICE in this repository.

Modified in this repository (Apache-2.0, section 4(b)): build options added.
No statement of a kept declaration was changed. The original header below is kept verbatim; it may
mention declarations or files that this port does not include.
-/
/-
  DBNHadamardCount -- Route C / C3, obligation L3a of
  telperion/docs/HADAMARD_PLAN_2026-09-23.md: zero counting from growth.

  For an entire function `f`, not identically zero, with `‖f z‖ ≤ A exp(B ‖z‖^ρ)`, the
  multiplicity-weighted sum `∑ ord_s(f) ‖s‖^(-p)` over the nonzero zeros `s` of `f` converges for
  every `p > ρ` (`summable_zero_multiplicity_rpow`).  This is the convergence-exponent half of
  Hadamard's theorem.

  Proof.  Jensen's inequality (`AnalyticOnNhd.sum_divisor_le`, Mathlib) at a centre `c` with
  `f c ≠ 0` bounds the number `n(r)` of zeros (with multiplicity) in `closedBall c r` by
  `(log A + B (‖c‖ + 2r)^ρ - log ‖f c‖) / log 2`.  Group the zeros with `‖s‖ > 1` dyadically by
  `k = ⌊log₂ ‖s‖⌋`: the group contributes at most `(2^k)^(-p) n(‖c‖ + 2^(k+1))`, which is
  dominated by a convergent geometric series since `p > ρ`.  The finitely many zeros with
  `‖s‖ ≤ 1` contribute a fixed amount.  Everything is pure Mathlib.

  Nothing here proves RH.  conjecture1_proved = False.
-/

set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000

open Metric Set Filter

namespace DBN

section Count

variable {f : ℂ → ℂ}

/-- An entire function that is not identically zero has finite order at every point. -/
lemma analyticOrderAt_ne_top_of_entire (hf : Differentiable ℂ f) (hne : ∃ z, f z ≠ 0) (z : ℂ) :
    analyticOrderAt f z ≠ ⊤ := by
  intro h
  rw [AnalyticOnNhd.analyticOrderAt_eq_top_iff_eq_zero z (fun w ↦ hf.analyticAt w)] at h
  obtain ⟨w, hw⟩ := hne
  exact hw (by rw [h]; rfl)

/-- For an entire function that is not identically zero, the divisor on any set `U` is the
natural-number order at points of `U`. -/
lemma divisor_eq_analyticOrderNatAt (hf : Differentiable ℂ f) (hne : ∃ z, f z ≠ 0) {U : Set ℂ}
    {z : ℂ} (hz : z ∈ U) :
    MeromorphicOn.divisor f U z = (analyticOrderNatAt f z : ℤ) := by
  rw [MeromorphicOn.AnalyticOnNhd.divisor_apply (fun w _ ↦ hf.analyticAt w) hz]
  obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.mp (analyticOrderAt_ne_top_of_entire hf hne z)
  rw [analyticOrderNatAt, ← hn]
  simp

/-- A zero of an entire function (not identically zero) has order at least one. -/
lemma one_le_analyticOrderNatAt (hf : Differentiable ℂ f) (hne : ∃ z, f z ≠ 0) {z : ℂ}
    (hz : f z = 0) : 1 ≤ analyticOrderNatAt f z := by
  have h1 : analyticOrderAt f z ≠ 0 := analyticOrderAt_ne_zero.mpr ⟨hf.analyticAt z, hz⟩
  have h2 := analyticOrderAt_ne_top_of_entire hf hne z
  rw [Nat.one_le_iff_ne_zero]
  intro h0
  rw [analyticOrderNatAt, ENat.toNat_eq_zero] at h0
  tauto

/-- The number of zeros of `f` in `closedBall c |r|`, counted with multiplicity. -/
noncomputable def zeroCount (f : ℂ → ℂ) (c : ℂ) (r : ℝ) : ℝ :=
  ((∑ᶠ u, MeromorphicOn.divisor f (closedBall c |r|) u : ℤ) : ℝ)

/-- The multiplicities of finitely many nonzero zeros inside `closedBall c |r|` add up to at most
the zero count. -/
lemma sum_ord_le_zeroCount (hf : Differentiable ℂ f) (hne : ∃ z, f z ≠ 0) {c : ℂ} {r : ℝ}
    (G : Finset {s : ℂ // f s = 0 ∧ s ≠ 0}) (hG : ∀ s ∈ G, (s : ℂ) ∈ closedBall c |r|) :
    ∑ s ∈ G, (analyticOrderNatAt f s : ℝ) ≤ zeroCount f c r := by
  classical
  set D := MeromorphicOn.divisor f (closedBall c |r|) with hD
  have hfin := D.finiteSupport (isCompact_closedBall c |r|)
  unfold zeroCount
  rw [← hD, finsum_eq_sum_of_support_subset (s := hfin.toFinset) _ (by simp), Int.cast_sum]
  have key : ∑ s ∈ G, (analyticOrderNatAt f s : ℝ)
      = ∑ u ∈ G.map (Function.Embedding.subtype _), ((D u : ℤ) : ℝ) := by
    rw [Finset.sum_map]
    refine Finset.sum_congr rfl fun s hs ↦ ?_
    rw [Function.Embedding.coe_subtype, hD, divisor_eq_analyticOrderNatAt hf hne (hG s hs)]
    simp
  rw [key]
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro u hu
    rw [Finset.mem_map] at hu
    obtain ⟨s, hs, rfl⟩ := hu
    rw [Set.Finite.mem_toFinset, Function.mem_support, Function.Embedding.coe_subtype, hD,
      divisor_eq_analyticOrderNatAt hf hne (hG s hs)]
    have := one_le_analyticOrderNatAt hf hne s.2.1
    exact_mod_cast (by omega : analyticOrderNatAt f s ≠ 0)
  · intro u _ _
    exact_mod_cast (MeromorphicOn.AnalyticOnNhd.divisor_nonneg (fun w _ ↦ hf.analyticAt w)) u

/-- **Jensen's inequality, made explicit for the growth bound.** -/
lemma zeroCount_le (hf : Differentiable ℂ f) {c : ℂ} (hc : f c ≠ 0) {A B ρ : ℝ} (hA : 1 ≤ A)
    (hB : 0 ≤ B) (hρ : 0 < ρ) (hgrowth : ∀ z, ‖f z‖ ≤ A * Real.exp (B * ‖z‖ ^ ρ))
    {r : ℝ} (hr : 0 < r) :
    zeroCount f c r ≤ (Real.log A + B * (‖c‖ + 2 * r) ^ ρ - Real.log ‖f c‖) / Real.log 2 := by
  have hA0 : 0 < A := by linarith
  set M : ℝ := A * Real.exp (B * (‖c‖ + 2 * r) ^ ρ) with hM
  have hM1 : 1 ≤ M := one_le_mul_of_one_le_of_one_le hA (Real.one_le_exp (by positivity))
  have hR : |(2 * r)| = 2 * r := abs_of_pos (by linarith)
  have hr' : |r| = r := abs_of_pos hr
  have h := AnalyticOnNhd.sum_divisor_le (c := c) (r := r) (R := 2 * r) (M := M)
    (by rw [hr']; exact hr) (by rw [hr', hR]; linarith) hM1
    (fun z _ ↦ hf.analyticAt z) hc ?_
  · unfold zeroCount
    convert h using 2
    · rw [hM, Real.log_div (by positivity) (norm_ne_zero_iff.mpr hc),
        Real.log_mul hA0.ne' (Real.exp_pos _).ne', Real.log_exp]
    · rw [mul_div_assoc, div_self hr.ne', mul_one]
  · intro z hz
    rw [mem_sphere_iff_norm, hR] at hz
    have hz' : ‖z‖ ≤ ‖c‖ + 2 * r := by
      calc ‖z‖ = ‖(z - c) + c‖ := by congr 1; ring
        _ ≤ ‖z - c‖ + ‖c‖ := norm_add_le _ _
        _ = ‖c‖ + 2 * r := by rw [hz]; ring
    calc ‖f z‖ ≤ A * Real.exp (B * ‖z‖ ^ ρ) := hgrowth z
      _ ≤ M := by
        rw [hM]
        gcongr

/-! ### Dyadic grouping -/

/-- The dyadic index `⌊log₂ ‖s‖⌋₊` of a point. -/
noncomputable def dyadicIdx (s : ℂ) : ℕ := ⌊Real.logb 2 ‖s‖⌋₊

lemma two_pow_dyadicIdx_le {s : ℂ} (hs : 1 < ‖s‖) : (2:ℝ) ^ dyadicIdx s ≤ ‖s‖ := by
  have h0 : 0 < ‖s‖ := by linarith
  have hl : 0 ≤ Real.logb 2 ‖s‖ := Real.logb_nonneg one_lt_two hs.le
  calc (2:ℝ) ^ dyadicIdx s = (2:ℝ) ^ (dyadicIdx s : ℝ) := (Real.rpow_natCast _ _).symm
    _ ≤ (2:ℝ) ^ Real.logb 2 ‖s‖ :=
        Real.rpow_le_rpow_of_exponent_le one_le_two (Nat.floor_le hl)
    _ = ‖s‖ := Real.rpow_logb two_pos (by norm_num) h0

lemma lt_two_pow_dyadicIdx_succ {s : ℂ} (hs : 1 < ‖s‖) :
    ‖s‖ < (2:ℝ) ^ (dyadicIdx s + 1) := by
  have h0 : 0 < ‖s‖ := by linarith
  calc ‖s‖ = (2:ℝ) ^ Real.logb 2 ‖s‖ := (Real.rpow_logb two_pos (by norm_num) h0).symm
    _ < (2:ℝ) ^ ((dyadicIdx s : ℝ) + 1) :=
        Real.rpow_lt_rpow_of_exponent_lt one_lt_two (Nat.lt_floor_add_one _)
    _ = (2:ℝ) ^ (dyadicIdx s + 1) := by
        rw [← Real.rpow_natCast]
        push_cast
        rfl

lemma two_pow_rpow_neg_mul (k : ℕ) (a b : ℝ) :
    ((2:ℝ) ^ k) ^ (-a) * ((2:ℝ) ^ k) ^ b = ((2:ℝ) ^ (b - a)) ^ k := by
  rw [← Real.rpow_natCast (2:ℝ) k, ← Real.rpow_mul (by norm_num), ← Real.rpow_mul (by norm_num),
    ← Real.rpow_add two_pos, ← Real.rpow_natCast ((2:ℝ) ^ (b - a)) k,
    ← Real.rpow_mul (by norm_num)]
  congr 1
  ring

lemma two_pow_rpow_neg (k : ℕ) (a : ℝ) : ((2:ℝ) ^ k) ^ (-a) = ((2:ℝ) ^ (-a)) ^ k := by
  rw [← Real.rpow_natCast (2:ℝ) k, ← Real.rpow_mul (by norm_num),
    ← Real.rpow_natCast ((2:ℝ) ^ (-a)) k, ← Real.rpow_mul (by norm_num)]
  congr 1
  ring

/-- The contribution of the `k`-th dyadic group of zeros (those with `2^k ≤ ‖s‖ < 2^(k+1)`) is
dominated by a geometric term. -/
lemma dyadic_group_sum_le (hf : Differentiable ℂ f) (hne : ∃ z, f z ≠ 0) {c : ℂ} (hc : f c ≠ 0)
    {A B ρ p : ℝ} (hA : 1 ≤ A) (hB : 0 ≤ B) (hρ : 0 < ρ) (hp : ρ < p)
    (hgrowth : ∀ z, ‖f z‖ ≤ A * Real.exp (B * ‖z‖ ^ ρ))
    (F : Finset {s : ℂ // f s = 0 ∧ s ≠ 0}) (hF : ∀ s ∈ F, 1 < ‖(s : ℂ)‖) (k : ℕ) :
    ∑ s ∈ F with dyadicIdx s.1 = k, (analyticOrderNatAt f s : ℝ) * ‖(s : ℂ)‖ ^ (-p)
      ≤ (B * (3 * ‖c‖ + 4) ^ ρ * ((2:ℝ) ^ (ρ - p)) ^ k
          + |Real.log A - Real.log ‖f c‖| * ((2:ℝ) ^ (-p)) ^ k) / Real.log 2 := by
  classical
  set G := F.filter (fun s : {s : ℂ // f s = 0 ∧ s ≠ 0} ↦ dyadicIdx s.1 = k) with hGdef
  have hG : ∀ s ∈ G, 1 < ‖(s : ℂ)‖ ∧ dyadicIdx (s : ℂ) = k := fun s hs ↦ by
    simp only [hGdef, Finset.mem_filter] at hs
    exact ⟨hF s hs.1, hs.2⟩
  set r : ℝ := ‖c‖ + 2 ^ (k + 1) with hr
  have hr0 : 0 < r := by positivity
  have hmem : ∀ s ∈ G, (s : ℂ) ∈ closedBall c |r| := by
    intro s hs
    rw [mem_closedBall_iff_norm, abs_of_pos hr0, hr]
    have := lt_two_pow_dyadicIdx_succ (hG s hs).1
    rw [(hG s hs).2] at this
    linarith [norm_sub_le (s : ℂ) c]
  have hpk : 0 < (2:ℝ) ^ k := by positivity
  have hlog : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hin : Real.log A + B * (‖c‖ + 2 * r) ^ ρ - Real.log ‖f c‖
      ≤ B * (3 * ‖c‖ + 4) ^ ρ * ((2:ℝ) ^ k) ^ ρ + |Real.log A - Real.log ‖f c‖| := by
    have h1 : (‖c‖ + 2 * r) ^ ρ ≤ (3 * ‖c‖ + 4) ^ ρ * ((2:ℝ) ^ k) ^ ρ := by
      rw [← Real.mul_rpow (by positivity) (by positivity)]
      apply Real.rpow_le_rpow (by positivity) _ hρ.le
      rw [hr, pow_succ]
      have : (1:ℝ) ≤ 2 ^ k := one_le_pow₀ (by norm_num)
      nlinarith [norm_nonneg c]
    have h2 : Real.log A - Real.log ‖f c‖ ≤ |Real.log A - Real.log ‖f c‖| := le_abs_self _
    nlinarith [mul_le_mul_of_nonneg_left h1 hB]
  have hnn : 0 ≤ ((2:ℝ) ^ k) ^ (-p) := Real.rpow_nonneg hpk.le _
  calc ∑ s ∈ G, (analyticOrderNatAt f s : ℝ) * ‖(s : ℂ)‖ ^ (-p)
      ≤ ∑ s ∈ G, (analyticOrderNatAt f s : ℝ) * ((2:ℝ) ^ k) ^ (-p) := by
        apply Finset.sum_le_sum
        intro s hs
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        apply Real.rpow_le_rpow_of_nonpos hpk _ (by linarith)
        rw [← (hG s hs).2]
        exact two_pow_dyadicIdx_le (hG s hs).1
    _ = ((2:ℝ) ^ k) ^ (-p) * ∑ s ∈ G, (analyticOrderNatAt f s : ℝ) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun s _ ↦ ?_
        ring
    _ ≤ ((2:ℝ) ^ k) ^ (-p) * zeroCount f c r :=
        mul_le_mul_of_nonneg_left (sum_ord_le_zeroCount hf hne G hmem) hnn
    _ ≤ ((2:ℝ) ^ k) ^ (-p)
          * ((Real.log A + B * (‖c‖ + 2 * r) ^ ρ - Real.log ‖f c‖) / Real.log 2) :=
        mul_le_mul_of_nonneg_left (zeroCount_le hf hc hA hB hρ hgrowth hr0) hnn
    _ ≤ ((2:ℝ) ^ k) ^ (-p)
          * ((B * (3 * ‖c‖ + 4) ^ ρ * ((2:ℝ) ^ k) ^ ρ + |Real.log A - Real.log ‖f c‖|)
              / Real.log 2) :=
        mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hin hlog.le) hnn
    _ = (B * (3 * ‖c‖ + 4) ^ ρ * ((2:ℝ) ^ (ρ - p)) ^ k
          + |Real.log A - Real.log ‖f c‖| * ((2:ℝ) ^ (-p)) ^ k) / Real.log 2 := by
        rw [← two_pow_rpow_neg_mul k p ρ, ← two_pow_rpow_neg k p]
        ring

/-- **L3a: convergence exponent.**  For an entire function `f`, not identically zero, with
`‖f z‖ ≤ A exp(B ‖z‖^ρ)`, and every `p > ρ`, the sum `∑ ord_s(f) ‖s‖^(-p)` over the nonzero
zeros `s` of `f` converges. -/
theorem summable_zero_multiplicity_rpow {f : ℂ → ℂ} (hf : Differentiable ℂ f) (hne : ∃ z, f z ≠ 0)
    {A B ρ p : ℝ} (hA : 1 ≤ A) (hB : 0 ≤ B) (hρ : 0 < ρ) (hp : ρ < p)
    (hgrowth : ∀ z, ‖f z‖ ≤ A * Real.exp (B * ‖z‖ ^ ρ)) :
    Summable (fun s : {s : ℂ // f s = 0 ∧ s ≠ 0} ↦
      (analyticOrderNatAt f s : ℝ) * ‖(s : ℂ)‖ ^ (-p)) := by
  classical
  obtain ⟨c, hc⟩ := hne
  have hne' : ∃ z, f z ≠ 0 := ⟨c, hc⟩
  set g : {s : ℂ // f s = 0 ∧ s ≠ 0} → ℝ :=
    fun s ↦ (analyticOrderNatAt f s : ℝ) * ‖(s : ℂ)‖ ^ (-p) with hg
  have hg0 : ∀ s, 0 ≤ g s := fun s ↦ by positivity
  -- the finitely many zeros in the closed unit ball
  have hsmall : {s : {s : ℂ // f s = 0 ∧ s ≠ 0} | ‖(s : ℂ)‖ ≤ 1}.Finite := by
    have hfin := (MeromorphicOn.divisor f (closedBall (0:ℂ) |1|)).finiteSupport
      (isCompact_closedBall _ _)
    refine (hfin.preimage (f := fun s : {s : ℂ // f s = 0 ∧ s ≠ 0} ↦ (s : ℂ))
      Subtype.val_injective.injOn).subset ?_
    intro s hs
    have hs : ‖(s : ℂ)‖ ≤ 1 := hs
    simp only [mem_preimage, Function.mem_support]
    have hs' : (s : ℂ) ∈ closedBall (0:ℂ) |1| := by
      rw [abs_one, mem_closedBall_zero_iff]
      exact hs
    rw [divisor_eq_analyticOrderNatAt hf hne' hs']
    have := one_le_analyticOrderNatAt hf hne' s.2.1
    exact_mod_cast (by omega : analyticOrderNatAt f s ≠ 0)
  set K₀ : ℝ := ∑ s ∈ hsmall.toFinset, g s with hK₀
  -- geometric constants
  set q₁ : ℝ := (2:ℝ) ^ (ρ - p) with hq₁def
  set q₂ : ℝ := (2:ℝ) ^ (-p) with hq₂def
  have hq₁ : q₁ < 1 := Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith)
  have hq₂ : q₂ < 1 := Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith)
  have hq₁0 : 0 ≤ q₁ := by positivity
  have hq₂0 : 0 ≤ q₂ := by positivity
  set C₁ : ℝ := B * (3 * ‖c‖ + 4) ^ ρ with hC₁def
  set C₂ : ℝ := |Real.log A - Real.log ‖f c‖| with hC₂def
  have hC₁ : 0 ≤ C₁ := by positivity
  have hC₂ : 0 ≤ C₂ := abs_nonneg _
  have hlog : 0 < Real.log 2 := Real.log_pos one_lt_two
  set K₁ : ℝ := (C₁ * (1 - q₁)⁻¹ + C₂ * (1 - q₂)⁻¹) / Real.log 2 with hK₁
  refine summable_of_sum_le hg0 (c := K₀ + K₁) (fun F ↦ ?_)
  rw [← Finset.sum_filter_add_sum_filter_not F (fun s ↦ ‖(s : ℂ)‖ ≤ 1)]
  apply add_le_add
  · apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro s hs
      simp only [Finset.mem_filter] at hs
      simpa using hs.2
    · intro s _ _
      exact hg0 s
  · set F₁ := F.filter (fun s : {s : ℂ // f s = 0 ∧ s ≠ 0} ↦ ¬ ‖(s : ℂ)‖ ≤ 1) with hF₁def
    have hF₁ : ∀ s ∈ F₁, 1 < ‖(s : ℂ)‖ := fun s hs ↦ by
      simp only [hF₁def, Finset.mem_filter] at hs
      exact lt_of_not_ge hs.2
    set J := F₁.sup (fun s : {s : ℂ // f s = 0 ∧ s ≠ 0} ↦ dyadicIdx (s : ℂ)) + 1 with hJ
    have hmaps : ∀ s ∈ F₁, dyadicIdx (s : ℂ) ∈ Finset.range J := fun s hs ↦ by
      rw [Finset.mem_range]
      exact Nat.lt_succ_of_le (Finset.le_sup (f := fun s : {s : ℂ // f s = 0 ∧ s ≠ 0} ↦ dyadicIdx (s : ℂ)) hs)
    rw [← Finset.sum_fiberwise_of_maps_to hmaps]
    have h1 : ∑ k ∈ Finset.range J, q₁ ^ k ≤ (1 - q₁)⁻¹ := by
      rw [← tsum_geometric_of_lt_one hq₁0 hq₁]
      exact (summable_geometric_of_lt_one hq₁0 hq₁).sum_le_tsum _ (fun k _ ↦ by positivity)
    have h2 : ∑ k ∈ Finset.range J, q₂ ^ k ≤ (1 - q₂)⁻¹ := by
      rw [← tsum_geometric_of_lt_one hq₂0 hq₂]
      exact (summable_geometric_of_lt_one hq₂0 hq₂).sum_le_tsum _ (fun k _ ↦ by positivity)
    calc ∑ k ∈ Finset.range J, ∑ s ∈ F₁ with dyadicIdx s.1 = k, g s
        ≤ ∑ k ∈ Finset.range J, (C₁ * q₁ ^ k + C₂ * q₂ ^ k) / Real.log 2 := by
          apply Finset.sum_le_sum
          intro k _
          exact dyadic_group_sum_le hf hne' hc hA hB hρ hp hgrowth F₁ hF₁ k
      _ = (C₁ * ∑ k ∈ Finset.range J, q₁ ^ k + C₂ * ∑ k ∈ Finset.range J, q₂ ^ k)
            / Real.log 2 := by
          rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, Finset.sum_div]
      _ ≤ K₁ := by
          apply div_le_div_of_nonneg_right _ hlog.le
          nlinarith [mul_le_mul_of_nonneg_left h1 hC₁, mul_le_mul_of_nonneg_left h2 hC₂]

end Count

end DBN

end -- Solutions.DBNPort.DBNHadamardCount

section -- Solutions.DBNPort.DBNHadamardProduct
/-
Provenance: ported from DrMurphyIsIn/qrh-debruijn-newman
(https://github.com/DrMurphyIsIn/qrh-debruijn-newman),
commit b96cb435c739ef83a541b92e5f9cb53793bb0db7, file lean/dbn/DBNHadamardProduct.lean,
which copies it byte-identically from DrMurphyIsIn/Arda (https://github.com/DrMurphyIsIn/Arda),
commit 9d224adfad0b78708dbcc4ab67d451e4b4bda859, file telperion/examples/dbn/lean/DBNHadamardProduct.lean.
Author: Peter W. Murphy.
Licensed under the Apache License, Version 2.0 (https://www.apache.org/licenses/LICENSE-2.0);
see LICENSE and NOTICE in this repository.

Modified in this repository (Apache-2.0, section 4(b)): build options added; the proof of
`norm_evenProduct_le` repaired for a newer Mathlib (as in the source repository's patch 0001).
No statement of a kept declaration was changed. The original header below is kept verbatim; it may
mention declarations or files that this port does not include.
-/
/-
  DBNHadamardProduct -- the even canonical product (Route C / C3, obligation L3b of
  telperion/docs/HADAMARD_PLAN_2026-09-23.md, section 3).

  For a sequence of reciprocal zeros `τ : ℕ → ℂ` with `∑ ‖τ k‖² < ∞`, the even genus-zero product

    evenProduct τ z := ∏' k, (1 − z² τ_k²)

  converges (`hasProd_evenProduct`), is entire (`differentiable_evenProduct`, locally uniform
  convergence), is even, equals `1` at the origin, satisfies the growth bound

    ‖evenProduct τ z‖ ≤ exp ((1 + 2/p) (∑' k, ‖τ k‖^p) ‖z‖^p)        (`norm_evenProduct_le`)

  for every `0 < p ≤ 2` with `∑ ‖τ k‖^p < ∞` (from `log(1 + x) ≤ (1 + 1/α) x^α`, `α = p/2`), vanishes
  exactly at the points `z` with `z² τ_k² = 1` for some `k` (`evenProduct_eq_zero_iff`), and its
  order of vanishing at such a `z ≠ 0` is the number of indices `k` with `z² τ_k² = 1`
  (`analyticOrderNatAt_evenProduct`): the product is split into the finitely many vanishing
  factors, each of order one, and a zero-free remainder.

  Everything here is abstract complex analysis and mentions neither `Φ` nor `H_t`.  WHAT IS NOT
  HERE: the zero counting of an entire function of finite order (L3a), the quotient argument and
  the Jensen-in-the-mean estimate (L3c/L3d), and the assembly of the Hadamard factorisation
  (L3e).  Nothing here proves RH.  conjecture1_proved = False.
-/

set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000

open Filter Topology

namespace DBN

/-! ### Generic products over an arbitrary index type -/

section generic

variable {ι : Type*} (τ : ι → ℂ)

/-- The factors, written in the `1 + f` shape used by Mathlib's product lemmas. -/
lemma factor_eq_one_add (z : ℂ) (k : ι) :
    1 - z ^ 2 * τ k ^ 2 = 1 + -(z ^ 2 * τ k ^ 2) := by ring

lemma factor_fun_eq (z : ℂ) :
    (fun k ↦ 1 - z ^ 2 * τ k ^ 2) = fun k ↦ 1 + -(z ^ 2 * τ k ^ 2) := by
  funext k; ring

lemma norm_neg_factor (z : ℂ) (k : ι) : ‖-(z ^ 2 * τ k ^ 2)‖ = ‖z‖ ^ 2 * ‖τ k‖ ^ 2 := by
  rw [norm_neg, norm_mul, norm_pow, norm_pow]

variable {τ}

/-- Summability of the factor norms at every point. -/
lemma summable_norm_neg_factor (hτ2 : Summable (fun k ↦ ‖τ k‖ ^ 2)) (z : ℂ) :
    Summable (fun k ↦ ‖-(z ^ 2 * τ k ^ 2)‖) := by
  simp_rw [norm_neg_factor]
  exact hτ2.mul_left _

/-- The product converges at every point. -/
theorem multipliable_factor (hτ2 : Summable (fun k ↦ ‖τ k‖ ^ 2)) (z : ℂ) :
    Multipliable (fun k ↦ 1 - z ^ 2 * τ k ^ 2) := by
  rw [factor_fun_eq]
  exact multipliable_one_add_of_summable (summable_norm_neg_factor hτ2 z)

/-- A finite product of the factors is entire. -/
lemma differentiable_finset_prod_factor (s : Finset ι) :
    Differentiable ℂ (fun w : ℂ ↦ ∏ k ∈ s, (1 - w ^ 2 * τ k ^ 2)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.prod_empty]; exact differentiable_const _
  | insert a s ha ih =>
    simp only [Finset.prod_insert ha]
    exact ((differentiable_const _).sub ((differentiable_id.pow 2).mul_const _)).mul ih

/-- The infinite product is entire: locally uniform convergence on every ball. -/
theorem differentiable_tprod_factor (hτ2 : Summable (fun k ↦ ‖τ k‖ ^ 2)) :
    Differentiable ℂ (fun z : ℂ ↦ ∏' k, (1 - z ^ 2 * τ k ^ 2)) := by
  intro z
  set R : ℝ := ‖z‖ + 1 with hR
  have hzR : z ∈ Metric.ball (0 : ℂ) R := by
    rw [Metric.mem_ball, dist_zero_right]; linarith
  have hDO : DifferentiableOn ℂ (fun z : ℂ ↦ ∏' k, (1 + -(z ^ 2 * τ k ^ 2)))
      (Metric.ball 0 R) := by
    have hu : Summable (fun k ↦ R ^ 2 * ‖τ k‖ ^ 2) := hτ2.mul_left _
    have hLU := Summable.hasProdLocallyUniformlyOn_one_add (K := Metric.ball (0 : ℂ) R)
      (f := fun k (x : ℂ) ↦ -(x ^ 2 * τ k ^ 2)) Metric.isOpen_ball hu ?_ ?_
    · have hT := hasProdLocallyUniformlyOn_iff_tendstoLocallyUniformlyOn.mp hLU
      refine hT.differentiableOn ?_ Metric.isOpen_ball
      refine Eventually.of_forall fun s ↦ ?_
      have := differentiable_finset_prod_factor (τ := τ) s
      simp_rw [factor_eq_one_add] at this
      exact this.differentiableOn
    · refine Eventually.of_forall fun k x hx ↦ ?_
      rw [norm_neg_factor]
      have hx' : ‖x‖ ≤ R := by
        rw [Metric.mem_ball, dist_zero_right] at hx; exact hx.le
      have hR0 : 0 ≤ R := by positivity
      gcongr
    · intro k
      exact ((continuous_id.pow 2).mul_const _).neg.continuousOn
  have : (fun z : ℂ ↦ ∏' k, (1 - z ^ 2 * τ k ^ 2))
      = fun z : ℂ ↦ ∏' k, (1 + -(z ^ 2 * τ k ^ 2)) := by
    funext w; simp_rw [factor_eq_one_add]
  rw [this]
  exact hDO.differentiableAt (Metric.isOpen_ball.mem_nhds hzR)

/-- The product is zero-free where all factors are. -/
theorem tprod_factor_ne_zero (hτ2 : Summable (fun k ↦ ‖τ k‖ ^ 2)) {z : ℂ}
    (hz : ∀ k, z ^ 2 * τ k ^ 2 ≠ 1) : ∏' k, (1 - z ^ 2 * τ k ^ 2) ≠ 0 := by
  rw [factor_fun_eq]
  refine tprod_one_add_ne_zero_of_summable (fun k ↦ ?_) (summable_norm_neg_factor hτ2 z)
  rw [← factor_eq_one_add]
  exact sub_ne_zero.mpr (Ne.symm (hz k))

end generic

/-! ### The even canonical product -/

/-- The even canonical product `∏' k, (1 − z² τ_k²)`. -/
noncomputable def evenProduct (τ : ℕ → ℂ) (z : ℂ) : ℂ := ∏' k, (1 - z ^ 2 * τ k ^ 2)

variable {τ : ℕ → ℂ}

theorem hasProd_evenProduct (hτ2 : Summable (fun k ↦ ‖τ k‖ ^ 2)) (z : ℂ) :
    HasProd (fun k ↦ 1 - z ^ 2 * τ k ^ 2) (evenProduct τ z) :=
  (multipliable_factor hτ2 z).hasProd

theorem differentiable_evenProduct (hτ2 : Summable (fun k ↦ ‖τ k‖ ^ 2)) :
    Differentiable ℂ (evenProduct τ) :=
  differentiable_tprod_factor hτ2

theorem evenProduct_zero (τ : ℕ → ℂ) : evenProduct τ 0 = 1 := by
  simp [evenProduct]

theorem evenProduct_neg (τ : ℕ → ℂ) (z : ℂ) : evenProduct τ (-z) = evenProduct τ z := by
  simp only [evenProduct, neg_sq]

/-! ### Growth -/

/-- `log (1 + x) ≤ (1 + 1/α) x^α` for `x ≥ 0` and `0 < α ≤ 1`. -/
lemma log_one_add_le_rpow {x α : ℝ} (hx : 0 ≤ x) (hα : 0 < α) (hα1 : α ≤ 1) :
    Real.log (1 + x) ≤ (1 + 1 / α) * x ^ α := by
  have hxα : 0 ≤ x ^ α := Real.rpow_nonneg hx _
  have h1α : 0 < 1 / α := by positivity
  rcases le_or_gt x 1 with hx1 | hx1
  · -- `log (1 + x) ≤ x ≤ x^α ≤ (1 + 1/α) x^α`
    have h1 : Real.log (1 + x) ≤ x := by
      have := Real.log_le_sub_one_of_pos (by linarith : 0 < 1 + x)
      linarith
    have h2 : x ≤ x ^ α := Real.self_le_rpow_of_le_one hx hx1 hα1
    nlinarith
  · -- `log (1 + x) ≤ log (2x) = log 2 + log x ≤ 1 + x^α/α ≤ (1 + 1/α) x^α`
    have hx0 : 0 < x := by linarith
    have h1 : Real.log (1 + x) ≤ Real.log (2 * x) :=
      Real.log_le_log (by linarith) (by linarith)
    have h2 : Real.log (2 * x) = Real.log 2 + Real.log x :=
      Real.log_mul (by norm_num) hx0.ne'
    have h3 : Real.log 2 ≤ 1 := by
      have := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)
      linarith
    have h4 : Real.log x ≤ x ^ α / α := Real.log_le_rpow_div hx hα
    have h5 : 1 ≤ x ^ α := Real.one_le_rpow hx1.le hα.le
    have h6 : x ^ α / α = 1 / α * x ^ α := by ring
    nlinarith

/-- `(‖z‖² ‖w‖²)^(p/2) = ‖z‖^p ‖w‖^p`. -/
lemma mul_sq_rpow_half (z w : ℂ) (p : ℝ) :
    (‖z‖ ^ 2 * ‖w‖ ^ 2) ^ (p / 2) = ‖z‖ ^ p * ‖w‖ ^ p := by
  have h : ∀ v : ℂ, (‖v‖ ^ 2) ^ (p / 2) = ‖v‖ ^ p := by
    intro v
    rw [← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg v)]
    congr 1
    push_cast
    ring
  rw [Real.mul_rpow (by positivity) (by positivity), h, h]

/-- One factor: `‖1 − z² τ_k²‖ ≤ exp ((1 + 2/p) ‖z‖^p ‖τ_k‖^p)`. -/
lemma norm_factor_le_exp {p : ℝ} (hp0 : 0 < p) (hp2 : p ≤ 2) (z : ℂ) (k : ℕ) :
    ‖1 - z ^ 2 * τ k ^ 2‖ ≤ Real.exp ((1 + 2 / p) * (‖z‖ ^ p * ‖τ k‖ ^ p)) := by
  set x : ℝ := ‖z‖ ^ 2 * ‖τ k‖ ^ 2 with hx
  have hx0 : 0 ≤ x := by positivity
  have h1 : ‖1 - z ^ 2 * τ k ^ 2‖ ≤ 1 + x := by
    calc ‖1 - z ^ 2 * τ k ^ 2‖ ≤ ‖(1 : ℂ)‖ + ‖z ^ 2 * τ k ^ 2‖ := norm_sub_le _ _
      _ = 1 + x := by rw [norm_one, norm_mul, norm_pow, norm_pow]
  have h2 : 1 + x = Real.exp (Real.log (1 + x)) := (Real.exp_log (by linarith)).symm
  have h3 : Real.log (1 + x) ≤ (1 + 1 / (p / 2)) * x ^ (p / 2) :=
    log_one_add_le_rpow hx0 (by positivity) (by linarith)
  have h4 : (1 + 1 / (p / 2)) * x ^ (p / 2) = (1 + 2 / p) * (‖z‖ ^ p * ‖τ k‖ ^ p) := by
    rw [hx, mul_sq_rpow_half]
    congr 1
    field_simp
  calc ‖1 - z ^ 2 * τ k ^ 2‖ ≤ 1 + x := h1
    _ = Real.exp (Real.log (1 + x)) := h2
    _ ≤ Real.exp ((1 + 2 / p) * (‖z‖ ^ p * ‖τ k‖ ^ p)) := by
        rw [Real.exp_le_exp, ← h4]; exact h3

/-- **Growth of the even canonical product**: for `0 < p ≤ 2` with `∑ ‖τ k‖^p < ∞`,
`‖evenProduct τ z‖ ≤ exp ((1 + 2/p) (∑' k, ‖τ k‖^p) ‖z‖^p)`. -/
theorem norm_evenProduct_le (hτ2 : Summable (fun k ↦ ‖τ k‖ ^ 2)) {p : ℝ} (hp0 : 0 < p)
    (hp2 : p ≤ 2) (hτp : Summable (fun k ↦ ‖τ k‖ ^ p)) (z : ℂ) :
    ‖evenProduct τ z‖ ≤ Real.exp ((1 + 2 / p) * (∑' k, ‖τ k‖ ^ p) * ‖z‖ ^ p) := by
  have hT : Tendsto (fun n ↦ ‖∏ k ∈ Finset.range n, (1 - z ^ 2 * τ k ^ 2)‖) atTop
      (𝓝 ‖evenProduct τ z‖) :=
    (hasProd_evenProduct hτ2 z).tendsto_prod_nat.norm
  refine le_of_tendsto' hT fun n ↦ ?_
  have hc : 0 ≤ (1 + 2 / p) * ‖z‖ ^ p := by positivity
  calc ‖∏ k ∈ Finset.range n, (1 - z ^ 2 * τ k ^ 2)‖
      ≤ ∏ k ∈ Finset.range n, ‖1 - z ^ 2 * τ k ^ 2‖ := Finset.norm_prod_le _ _
    _ ≤ ∏ k ∈ Finset.range n, Real.exp ((1 + 2 / p) * (‖z‖ ^ p * ‖τ k‖ ^ p)) :=
        Finset.prod_le_prod (fun k _ ↦ norm_nonneg _)  -- port: `prod_le_prod₀` is `prod_le_prod` on Mathlib 0df444a
          (fun k _ ↦ norm_factor_le_exp hp0 hp2 z k)
    _ = Real.exp (∑ k ∈ Finset.range n, (1 + 2 / p) * (‖z‖ ^ p * ‖τ k‖ ^ p)) :=
        (Real.exp_sum _ _).symm
    _ = Real.exp ((1 + 2 / p) * ‖z‖ ^ p * ∑ k ∈ Finset.range n, ‖τ k‖ ^ p) := by
        congr 1
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        ring
    _ ≤ Real.exp ((1 + 2 / p) * (∑' k, ‖τ k‖ ^ p) * ‖z‖ ^ p) := by
        rw [Real.exp_le_exp]
        have hs : ∑ k ∈ Finset.range n, ‖τ k‖ ^ p ≤ ∑' k, ‖τ k‖ ^ p :=
          hτp.sum_le_tsum _ (fun k _ ↦ by positivity)
        calc (1 + 2 / p) * ‖z‖ ^ p * ∑ k ∈ Finset.range n, ‖τ k‖ ^ p
            ≤ (1 + 2 / p) * ‖z‖ ^ p * ∑' k, ‖τ k‖ ^ p := by gcongr
          _ = (1 + 2 / p) * (∑' k, ‖τ k‖ ^ p) * ‖z‖ ^ p := by ring

/-! ### Zeros -/

/-- A product sequence with a vanishing factor converges to zero. -/
lemma eq_zero_of_hasProd_of_eq_zero {g : ℕ → ℂ} {L : ℂ} (h : HasProd g L) {k₀ : ℕ}
    (hk₀ : g k₀ = 0) : L = 0 := by
  have hT := h.tendsto_prod_nat
  have hev : (fun _ : ℕ ↦ (0 : ℂ)) =ᶠ[atTop] fun n ↦ ∏ k ∈ Finset.range n, g k := by
    filter_upwards [eventually_gt_atTop k₀] with n hn
    rw [Finset.prod_eq_zero (Finset.mem_range.mpr hn) hk₀]
  exact tendsto_nhds_unique hT (tendsto_const_nhds.congr' hev)

/-- The zeros of the even canonical product are exactly the points `z` with `z² τ_k² = 1`. -/
theorem evenProduct_eq_zero_iff (hτ2 : Summable (fun k ↦ ‖τ k‖ ^ 2)) (z : ℂ) :
    evenProduct τ z = 0 ↔ ∃ k, z ^ 2 * τ k ^ 2 = 1 := by
  constructor
  · intro h0
    by_contra hne
    push Not at hne
    exact tprod_factor_ne_zero hτ2 hne h0
  · rintro ⟨k, hk⟩
    exact eq_zero_of_hasProd_of_eq_zero (hasProd_evenProduct hτ2 z) (k₀ := k)
      (sub_eq_zero.mpr hk.symm)

/-- The even canonical product does not vanish at `z` when no factor does. -/
theorem evenProduct_ne_zero (hτ2 : Summable (fun k ↦ ‖τ k‖ ^ 2)) {z : ℂ}
    (hz : ∀ k, z ^ 2 * τ k ^ 2 ≠ 1) : evenProduct τ z ≠ 0 :=
  tprod_factor_ne_zero hτ2 hz

/-- Only finitely many factors vanish at a given point. -/
theorem finite_setOf_factor_eq_zero (hτ2 : Summable (fun k ↦ ‖τ k‖ ^ 2)) (z : ℂ) :
    {k | z ^ 2 * τ k ^ 2 = 1}.Finite := by
  rcases eq_or_ne z 0 with rfl | hz
  · have : {k : ℕ | (0 : ℂ) ^ 2 * τ k ^ 2 = 1} = ∅ := by
      ext k; simp
    rw [this]; exact Set.finite_empty
  · have hzpos : 0 < ‖z‖ ^ 2 := by positivity
    have hT : Tendsto (fun k ↦ ‖τ k‖ ^ 2) cofinite (𝓝 0) := hτ2.tendsto_cofinite_zero
    have hev : ∀ᶠ k in cofinite, ‖τ k‖ ^ 2 < (‖z‖ ^ 2)⁻¹ :=
      hT.eventually_lt_const (by positivity)
    have hfin : {k | ¬ (‖τ k‖ ^ 2 < (‖z‖ ^ 2)⁻¹)}.Finite := eventually_cofinite.mp hev
    refine hfin.subset fun k hk ↦ ?_
    simp only [Set.mem_ofPred_eq] at hk ⊢
    have h1 : ‖z‖ ^ 2 * ‖τ k‖ ^ 2 = 1 := by
      have := congrArg norm hk
      rwa [norm_mul, norm_pow, norm_pow, norm_one] at this
    have h2 : ‖τ k‖ ^ 2 = (‖z‖ ^ 2)⁻¹ := eq_inv_of_mul_eq_one_right h1
    rw [h2]; exact lt_irrefl _

/-! ### Order of vanishing -/

/-- A vanishing factor has order exactly one at `z ≠ 0`. -/
lemma analyticOrderAt_factor {z : ℂ} (hz : z ≠ 0) {k : ℕ} (hk : z ^ 2 * τ k ^ 2 = 1) :
    analyticOrderAt (fun w : ℂ ↦ 1 - w ^ 2 * τ k ^ 2) z = 1 := by
  have hd : Differentiable ℂ (fun w : ℂ ↦ 1 - w ^ 2 * τ k ^ 2) :=
    (differentiable_const _).sub ((differentiable_id.pow 2).mul_const _)
  refine (hd.analyticAt z).analyticOrderAt_eq_one_of_zero_deriv_ne_zero ?_ ?_
  · exact sub_eq_zero.mpr hk.symm
  · have hD : HasDerivAt (fun w : ℂ ↦ 1 - w ^ 2 * τ k ^ 2) (-(2 * z * τ k ^ 2)) z := by
      have := ((hasDerivAt_pow 2 z).mul_const (τ k ^ 2)).const_sub 1
      simpa using this
    rw [hD.deriv]
    have hτ : τ k ^ 2 ≠ 0 := by
      intro h0; rw [h0, mul_zero] at hk; exact zero_ne_one hk
    exact neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero two_ne_zero hz) hτ)

/-- The order of a finite product of vanishing factors is its cardinality. -/
lemma analyticOrderAt_finset_prod_factor {z : ℂ} (hz : z ≠ 0) (s : Finset ℕ)
    (hs : ∀ k ∈ s, z ^ 2 * τ k ^ 2 = 1) :
    analyticOrderAt (fun w : ℂ ↦ ∏ k ∈ s, (1 - w ^ 2 * τ k ^ 2)) z = (s.card : ℕ∞) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty, Finset.card_empty, Nat.cast_zero]
    exact (analyticAt_const).analyticOrderAt_eq_zero.mpr one_ne_zero
  | insert a s ha ih =>
    have hfun : (fun w : ℂ ↦ ∏ k ∈ insert a s, (1 - w ^ 2 * τ k ^ 2))
        = (fun w : ℂ ↦ 1 - w ^ 2 * τ a ^ 2) * (fun w : ℂ ↦ ∏ k ∈ s, (1 - w ^ 2 * τ k ^ 2)) := by
      funext w
      simp only [Pi.mul_apply, Finset.prod_insert ha]
    have ha' : AnalyticAt ℂ (fun w : ℂ ↦ 1 - w ^ 2 * τ a ^ 2) z :=
      ((differentiable_const _).sub ((differentiable_id.pow 2).mul_const _)).analyticAt z
    have hs' : AnalyticAt ℂ (fun w : ℂ ↦ ∏ k ∈ s, (1 - w ^ 2 * τ k ^ 2)) z :=
      (differentiable_finset_prod_factor (τ := τ) s).analyticAt z
    rw [hfun, analyticOrderAt_mul ha' hs',
      analyticOrderAt_factor hz (hs a (Finset.mem_insert_self a s)),
      ih (fun k hk ↦ hs k (Finset.mem_insert_of_mem hk)), Finset.card_insert_of_notMem ha]
    push_cast
    ring

/-- Splitting the product at a point: the vanishing factors times the rest. -/
lemma evenProduct_eq_finset_prod_mul (hτ2 : Summable (fun k ↦ ‖τ k‖ ^ 2)) (s : Finset ℕ)
    (w : ℂ) :
    evenProduct τ w = (∏ k ∈ s, (1 - w ^ 2 * τ k ^ 2))
      * ∏' k : ↥((s : Set ℕ)ᶜ), (1 - w ^ 2 * τ k ^ 2) := by
  have h1 : Multipliable ((fun k ↦ 1 - w ^ 2 * τ k ^ 2) ∘ (Subtype.val : (↑s : Set ℕ) → ℕ)) := by
    have := Finset.hasProd s (fun k ↦ 1 - w ^ 2 * τ k ^ 2)
    exact this.multipliable
  have h2 : Multipliable ((fun k ↦ 1 - w ^ 2 * τ k ^ 2) ∘ (Subtype.val : ↥((s : Set ℕ)ᶜ) → ℕ)) := by
    have hτ2' : Summable (fun k : ↥((s : Set ℕ)ᶜ) ↦ ‖τ k‖ ^ 2) := hτ2.subtype _
    exact multipliable_factor (τ := fun k : ↥((s : Set ℕ)ᶜ) ↦ τ k) hτ2' w
  have := Multipliable.tprod_mul_tprod_compl (s := (↑s : Set ℕ)) h1 h2
  have h3 : ∏' x : (↑s : Set ℕ), (1 - w ^ 2 * τ x ^ 2) = ∏ k ∈ s, (1 - w ^ 2 * τ k ^ 2) := by
    rw [tprod_fintype]
    exact Finset.prod_coe_sort s (fun k ↦ 1 - w ^ 2 * τ k ^ 2)
  rw [evenProduct, ← this, h3]

/-- **Order of the even canonical product** at `z ≠ 0`: the number of vanishing factors. -/
theorem analyticOrderNatAt_evenProduct (hτ2 : Summable (fun k ↦ ‖τ k‖ ^ 2)) {z : ℂ} (hz : z ≠ 0) :
    analyticOrderNatAt (evenProduct τ) z = (finite_setOf_factor_eq_zero hτ2 z).toFinset.card := by
  set s : Finset ℕ := (finite_setOf_factor_eq_zero hτ2 z).toFinset with hs_def
  have hmem : ∀ k, k ∈ s ↔ z ^ 2 * τ k ^ 2 = 1 := fun k ↦ by
    rw [hs_def, Set.Finite.mem_toFinset]; rfl
  -- the remainder product over the complement
  set Q : ℂ → ℂ := fun w ↦ ∏' k : ↥((s : Set ℕ)ᶜ), (1 - w ^ 2 * τ k ^ 2) with hQ
  have hτ2' : Summable (fun k : ↥((s : Set ℕ)ᶜ) ↦ ‖τ k‖ ^ 2) := hτ2.subtype _
  have hQd : Differentiable ℂ Q := differentiable_tprod_factor hτ2'
  have hQz : Q z ≠ 0 := by
    refine tprod_factor_ne_zero hτ2' fun k ↦ ?_
    have hk : (k : ℕ) ∉ s := k.2
    exact fun h ↦ hk ((hmem k).mpr h)
  have hsplit : evenProduct τ = (fun w ↦ ∏ k ∈ s, (1 - w ^ 2 * τ k ^ 2)) * Q := by
    funext w
    rw [Pi.mul_apply, evenProduct_eq_finset_prod_mul hτ2 s w]
  have hord : analyticOrderAt (evenProduct τ) z = (s.card : ℕ∞) := by
    rw [hsplit, analyticOrderAt_mul ((differentiable_finset_prod_factor (τ := τ) s).analyticAt z)
        (hQd.analyticAt z),
      analyticOrderAt_finset_prod_factor hz s (fun k hk ↦ (hmem k).mp hk),
      (hQd.analyticAt z).analyticOrderAt_eq_zero.mpr hQz, add_zero]
  rw [analyticOrderNatAt, hord]
  simp

end DBN

end -- Solutions.DBNPort.DBNHadamardProduct

section -- Solutions.DBNPort.DBNHadamardMean
/-
Provenance: ported from DrMurphyIsIn/qrh-debruijn-newman
(https://github.com/DrMurphyIsIn/qrh-debruijn-newman),
commit b96cb435c739ef83a541b92e5f9cb53793bb0db7, file lean/dbn/DBNHadamardMean.lean,
which copies it byte-identically from DrMurphyIsIn/Arda (https://github.com/DrMurphyIsIn/Arda),
commit 9d224adfad0b78708dbcc4ab67d451e4b4bda859, file telperion/examples/dbn/lean/DBNHadamardMean.lean.
Author: Peter W. Murphy.
Licensed under the Apache License, Version 2.0 (https://www.apache.org/licenses/LICENSE-2.0);
see LICENSE and NOTICE in this repository.

Modified in this repository (Apache-2.0, section 4(b)): build options added; the proofs of
`circleAverage_log_norm_nonneg` and `circleAverage_posLog_norm_le` repaired for a newer Mathlib (the
second as in the source repository's patch 0002).
No statement of a kept declaration was changed. The original header below is kept verbatim; it may
mention declarations or files that this port does not include.
-/
/-
  DBNHadamardMean -- the two analytic inputs of the Hadamard factorisation (Route C / C3,
  obligation L3 of telperion/docs/DESIGN_RH_dbn_debruijn_real_zeros_2026-09-22.md; plan
  telperion/docs/HADAMARD_PLAN_2026-09-23.md, steps L3c and L3d) that replace the classical
  minimum-modulus estimate for the canonical product by Jensen's formula IN THE MEAN.

  * `exists_exp_eq_of_ne_zero` (L3c): a zero-free entire function `g` is `exp ∘ H` for an entire
    `H` (primitive of `g'/g` via `Differentiable.isExactOn_univ`, constant adjusted by `Complex.log`).

  * `circleAverage_abs_re_le` (L3d): if `f = g · z^{2m} · P₀` with `g = exp ∘ H` zero-free,
    `P₀ 0 = 1`, `‖f z‖ ≤ A e^{B ‖z‖^p}` and `‖P₀ z‖ ≤ e^{K ‖z‖^p}`, then for every `R ≥ 1`

      circleAverage |Re H| 0 R ≤ 2 (log A + (B + K) R^p) + |Re H 0|.

    Proof.  `Re H = log ‖g‖`, and on the circle `|Im| = R`, off the finitely many zeros of `P₀`,
    `log ‖g‖ = log ‖f‖ − 2m log R − log ‖P₀‖ ≤ (log A + B R^p) + (log ‖P₀‖)⁻`.  The negative part
    of `log ‖P₀‖` is controlled in the mean by Jensen's formula for `P₀` (`P₀ 0 = 1`, all divisor
    terms non-negative): `circleAverage (log ‖P₀‖) ≥ 0`, hence
    `circleAverage (log ‖P₀‖)⁻ ≤ circleAverage log⁺ ‖P₀‖ ≤ K R^p`.  The mean value property of the
    harmonic function `Re H` and `|x| = 2 x⁺ − x` finish the estimate.  The finitely many zeros of
    `P₀` on the circle are removed by a codiscrete congruence of circle averages.

  This is where the classical proof needs a lower bound `log ‖P₀‖ ≥ −r^p` on circles avoiding the
  zeros (Cartan / Boutroux-Cartan); the mean version above is all the Borel-Caratheodory step
  (L3e) needs.  Pure Mathlib; nothing here mentions `Φ`, `H_t` or `ξ`.  Nothing here proves RH.
  conjecture1_proved = False.
-/

set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000

open Real Set Filter Topology

namespace DBN

/-! ### L3c: logarithm of a zero-free entire function -/

/-- A zero-free entire function is the exponential of an entire function. -/
theorem exists_exp_eq_of_ne_zero {g : ℂ → ℂ} (hg : Differentiable ℂ g) (h0 : ∀ z, g z ≠ 0) :
    ∃ H : ℂ → ℂ, Differentiable ℂ H ∧ ∀ z, Complex.exp (H z) = g z := by
  have hu : Differentiable ℂ (fun z ↦ deriv g z / g z) := hg.deriv.div hg h0
  obtain ⟨H₀, hH₀⟩ := hu.isExactOn_univ
  have hH₀d : Differentiable ℂ H₀ := fun z ↦ (hH₀ z (mem_univ z)).differentiableAt
  set F : ℂ → ℂ := fun z ↦ g z * Complex.exp (-H₀ z) with hF_def
  have hF : ∀ z, HasDerivAt F 0 z := by
    intro z
    have h1 : HasDerivAt g (deriv g z) z := (hg z).hasDerivAt
    have h2 : HasDerivAt (fun z ↦ Complex.exp (-H₀ z))
        (Complex.exp (-H₀ z) * (-(deriv g z / g z))) z :=
      (hH₀ z (mem_univ z)).neg.cexp
    refine (h1.mul h2).congr_deriv ?_
    have hgz := h0 z
    field_simp
    ring
  have hFd : Differentiable ℂ F := fun z ↦ (hF z).differentiableAt
  have hconst : ∀ z, F z = F 0 :=
    fun z ↦ is_const_of_deriv_eq_zero hFd (fun z ↦ (hF z).deriv) z 0
  have hF0 : F 0 ≠ 0 := mul_ne_zero (h0 0) (Complex.exp_ne_zero _)
  refine ⟨fun z ↦ H₀ z + Complex.log (F 0), hH₀d.add_const _, fun z ↦ ?_⟩
  rw [Complex.exp_add, Complex.exp_log hF0, ← hconst z]
  simp only [hF_def]
  rw [← mul_assoc, mul_comm (Complex.exp (H₀ z)), mul_assoc, ← Complex.exp_add, add_neg_cancel,
    Complex.exp_zero, mul_one]

/-! ### L3d: the mean estimate -/

/-- `|x| = 2 max x 0 − x`. -/
lemma abs_eq_two_mul_max_sub (x : ℝ) : |x| = 2 * max x 0 - x := by
  rcases le_total x 0 with h | h
  · rw [abs_of_nonpos h, max_eq_right h]; ring
  · rw [abs_of_nonneg h, max_eq_left h]; ring

/-- `log⁺ (exp t) = t` for `t ≥ 0`. -/
lemma posLog_exp_of_nonneg {t : ℝ} (ht : 0 ≤ t) : Real.posLog (Real.exp t) = t := by
  rw [Real.posLog_eq_log (by rw [abs_of_pos (Real.exp_pos t)]; exact Real.one_le_exp ht),
    Real.log_exp]

/-- Mean value property for the real part of an entire function. -/
lemma circleAverage_re_eq {H : ℂ → ℂ} (hH : Differentiable ℂ H) (R : ℝ) :
    circleAverage (fun z ↦ (H z).re) 0 R = (H 0).re :=
  InnerProductSpace.HarmonicOnNhd.circleAverage_eq
    (fun x _ ↦ (hH.analyticAt x).harmonicAt_re)

/-- Port shim (Mathlib 0df444a): Jensen's formula for a function analytic on the closed disc and
nonzero at the centre, in the form of the newer `AnalyticOnNhd.circleAverage_log_norm`. -/
lemma circleAverage_log_norm_port {c : ℂ} {R : ℝ} {g : ℂ → ℂ} (hR : R ≠ 0)
    (h₁g : AnalyticOnNhd ℂ g (Metric.closedBall c |R|)) (h₂g : g c ≠ 0) :
    circleAverage (fun z ↦ Real.log ‖g z‖) c R
      = ∑ᶠ u, MeromorphicOn.divisor g (Metric.closedBall c |R|) u * Real.log (R * ‖c - u‖⁻¹)
        + Real.log ‖g c‖ := by
  rw [MeromorphicOn.circleAverage_log_norm hR h₁g.meromorphicOn,
    (h₁g c (by simp)).meromorphicTrailingCoeffAt_of_ne_zero h₂g]
  have hc : MeromorphicOn.divisor g (Metric.closedBall c |R|) c = 0 := by
    rw [MeromorphicOn.AnalyticOnNhd.divisor_apply h₁g (by simp)]
    rw [(h₁g c (by simp)).analyticOrderAt_eq_zero.mpr h₂g]
    simp
  rw [hc]; simp

/-- Jensen in the mean: for `P₀` entire with `P₀ 0 = 1`, `circleAverage (log ‖P₀‖) 0 R ≥ 0`. -/
lemma circleAverage_log_norm_nonneg {P₀ : ℂ → ℂ} (hP₀ : Differentiable ℂ P₀) (hP₀0 : P₀ 0 = 1)
    {R : ℝ} (hR : 0 < R) :
    0 ≤ circleAverage (fun z ↦ Real.log ‖P₀ z‖) 0 R := by
  have hana : AnalyticOnNhd ℂ P₀ (Metric.closedBall 0 |R|) := fun x _ ↦ hP₀.analyticAt x
  have hne : P₀ 0 ≠ 0 := by rw [hP₀0]; exact one_ne_zero
  rw [circleAverage_log_norm_port hR.ne' hana hne, hP₀0, norm_one, Real.log_one, add_zero]
  set D := MeromorphicOn.divisor P₀ (Metric.closedBall 0 |R|) with hD
  have hDnn : 0 ≤ D := MeromorphicOn.AnalyticOnNhd.divisor_nonneg hana
  have hD0 : D 0 = 0 := by
    rw [hD, MeromorphicOn.AnalyticOnNhd.divisor_apply hana (by simp)]
    rw [(hana 0 (by simp)).analyticOrderAt_eq_zero.mpr hne]
    simp
  refine finsum_nonneg fun u ↦ ?_
  by_cases hu : D u = 0
  · rw [hu]; simp
  · have hu0 : u ≠ 0 := by rintro rfl; exact hu hD0
    have hmem : u ∈ Metric.closedBall (0 : ℂ) |R| := D.supportWithinDomain hu
    have hDu : (0 : ℝ) ≤ (D u : ℝ) := by exact_mod_cast hDnn u
    refine mul_nonneg hDu (Real.log_nonneg ?_)
    rw [zero_sub, norm_neg, ← div_eq_mul_inv]
    rw [Metric.mem_closedBall, dist_zero_right, abs_of_pos hR] at hmem
    exact (one_le_div (norm_pos_iff.mpr hu0)).mpr hmem

/-- The positive part of `log ‖P₀‖` is bounded in the mean by the growth bound. -/
lemma circleAverage_posLog_norm_le {P₀ : ℂ → ℂ} (hP₀ : Differentiable ℂ P₀)
    {K p : ℝ} (hK : 0 ≤ K) (_hp : 0 ≤ p)
    (hPgrowth : ∀ z, ‖P₀ z‖ ≤ Real.exp (K * ‖z‖ ^ p)) {R : ℝ} (hR : 0 < R) :
    circleAverage (fun z ↦ Real.posLog ‖P₀ z‖) 0 R ≤ K * R ^ p := by
  have hmero : MeromorphicOn P₀ (Metric.sphere (0 : ℂ) |R|) :=
    AnalyticOnNhd.meromorphicOn (fun x _ ↦ hP₀.analyticAt x)
  refine circleAverage_mono_on_of_le_circle hmero.circleIntegrable_posLog_norm fun z hz ↦ ?_
  rw [Metric.mem_sphere, dist_zero_right, abs_of_pos hR] at hz
  calc Real.posLog ‖P₀ z‖ ≤ Real.posLog (Real.exp (K * ‖z‖ ^ p)) :=
        Real.posLog_le_posLog (norm_nonneg _) (hPgrowth z)
    _ = K * ‖z‖ ^ p := posLog_exp_of_nonneg (mul_nonneg hK (Real.rpow_nonneg (norm_nonneg _) _))
    _ = K * R ^ p := by rw [hz]

/-- **The mean estimate (L3d).** -/
theorem circleAverage_abs_re_le {f P₀ g H : ℂ → ℂ} {m : ℕ}
    (_hf : Differentiable ℂ f) (hP₀ : Differentiable ℂ P₀) (hP₀0 : P₀ 0 = 1)
    (hH : Differentiable ℂ H) (hgH : ∀ z, Complex.exp (H z) = g z)
    (hfg : ∀ z, f z = g z * (z ^ (2 * m) * P₀ z))
    {A B K p : ℝ} (hA : 1 ≤ A) (hB : 0 ≤ B) (hK : 0 ≤ K) (hp : 0 ≤ p)
    (hfgrowth : ∀ z, ‖f z‖ ≤ A * Real.exp (B * ‖z‖ ^ p))
    (hPgrowth : ∀ z, ‖P₀ z‖ ≤ Real.exp (K * ‖z‖ ^ p))
    {R : ℝ} (hR : 1 ≤ R) :
    circleAverage (fun z ↦ |(H z).re|) 0 R ≤ 2 * (Real.log A + (B + K) * R ^ p) + |(H 0).re| := by
  have hRpos : 0 < R := by linarith
  have hRabs : |R| = R := abs_of_pos hRpos
  set u : ℂ → ℝ := fun z ↦ (H z).re with hu_def
  have hu_cont : Continuous u := Complex.continuous_re.comp hH.continuous
  have hu_int : CircleIntegrable u 0 R := hu_cont.continuousOn.circleIntegrable'
  have hmax_int : CircleIntegrable (fun z ↦ max (u z) 0) 0 R :=
    (hu_cont.max continuous_const).continuousOn.circleIntegrable'
  -- the constant part of the bound
  set L : ℝ := Real.log A + B * R ^ p with hL_def
  have hL : 0 ≤ L := add_nonneg (Real.log_nonneg hA)
    (mul_nonneg hB (Real.rpow_nonneg hRpos.le _))
  -- the comparison function
  set ψ : ℂ → ℝ := fun z ↦ L + Real.posLog ‖P₀ z‖ - Real.log ‖P₀ z‖ with hψ_def
  have hmero : MeromorphicOn P₀ (Metric.sphere (0 : ℂ) |R|) :=
    AnalyticOnNhd.meromorphicOn (fun x _ ↦ hP₀.analyticAt x)
  have hψ_int : CircleIntegrable ψ 0 R := by
    have h1 : CircleIntegrable (fun z ↦ L + Real.posLog ‖P₀ z‖) 0 R :=
      (circleIntegrable_const L 0 R).add hmero.circleIntegrable_posLog_norm
    exact h1.sub hmero.circleIntegrable_log_norm
  have hψ_nonneg : ∀ z, 0 ≤ ψ z := by
    intro z
    simp only [hψ_def]
    have : Real.log ‖P₀ z‖ ≤ Real.posLog ‖P₀ z‖ := by
      rw [Real.posLog_apply]; exact le_max_right _ _
    linarith
  -- pointwise bound off the zeros of `P₀` on the circle
  have hpt : ∀ z ∈ Metric.sphere (0 : ℂ) |R|, P₀ z ≠ 0 → max (u z) 0 ≤ ψ z := by
    intro z hz hPz
    rw [Metric.mem_sphere, dist_zero_right, hRabs] at hz
    refine max_le ?_ (hψ_nonneg z)
    have hz0 : z ≠ 0 := by
      intro h; rw [h, norm_zero] at hz; linarith
    have hg : g z ≠ 0 := by rw [← hgH z]; exact Complex.exp_ne_zero _
    have hu_eq : u z = Real.log ‖g z‖ := by
      simp only [hu_def]
      rw [← hgH z, Complex.norm_exp, Real.log_exp]
    have hnorm : ‖f z‖ = ‖g z‖ * (‖z‖ ^ (2 * m) * ‖P₀ z‖) := by
      rw [hfg z, norm_mul, norm_mul, norm_pow]
    have hgpos : 0 < ‖g z‖ := norm_pos_iff.mpr hg
    have hPpos : 0 < ‖P₀ z‖ := norm_pos_iff.mpr hPz
    have hzpos : 0 < ‖z‖ ^ (2 * m) := pow_pos (norm_pos_iff.mpr hz0) _
    have hlogf : Real.log ‖f z‖ = Real.log ‖g z‖ + (2 * m) * Real.log ‖z‖ + Real.log ‖P₀ z‖ := by
      rw [hnorm, Real.log_mul hgpos.ne' (mul_pos hzpos hPpos).ne', Real.log_mul hzpos.ne' hPpos.ne',
        Real.log_pow]
      push_cast
      ring
    have hlogz : 0 ≤ (2 * m : ℝ) * Real.log ‖z‖ :=
      mul_nonneg (by positivity) (Real.log_nonneg (by rw [hz]; exact hR))
    have hlogf_le : Real.log ‖f z‖ ≤ L := by
      calc Real.log ‖f z‖ ≤ Real.log (A * Real.exp (B * ‖z‖ ^ p)) :=
            Real.log_le_log (by rw [hnorm]; positivity) (hfgrowth z)
        _ = Real.log A + B * ‖z‖ ^ p := by
            rw [Real.log_mul (by linarith) (Real.exp_pos _).ne', Real.log_exp]
        _ = L := by rw [hL_def, hz]
    have hpos : 0 ≤ Real.posLog ‖P₀ z‖ := Real.posLog_nonneg
    simp only [hψ_def]
    rw [hu_eq]
    linarith
  -- remove the zeros of `P₀` on the circle by a codiscrete congruence
  set φ : ℂ → ℝ := fun z ↦ if P₀ z = 0 then ψ z else max (u z) 0 with hφ_def
  have hcod : (fun z ↦ max (u z) 0) =ᶠ[codiscreteWithin (Metric.sphere (0 : ℂ) |R|)] φ := by
    have hmem : P₀ ⁻¹' {0}ᶜ ∈ codiscreteWithin (Metric.sphere (0 : ℂ) |R|) :=
      Filter.codiscreteWithin_mono (subset_univ _)
        (AnalyticOnNhd.preimage_zero_mem_codiscrete (fun x _ ↦ hP₀.analyticAt x)
          (x := 0) (by rw [hP₀0]; exact one_ne_zero))
    filter_upwards [hmem] with z hz
    simp only [mem_preimage, mem_compl_iff, mem_singleton_iff] at hz
    simp [hφ_def, hz]
  have hφ_int : CircleIntegrable φ 0 R := hmax_int.congr_codiscreteWithin hcod
  have hφ_le : ∀ z ∈ Metric.sphere (0 : ℂ) |R|, φ z ≤ ψ z := by
    intro z hz
    simp only [hφ_def]
    split_ifs with h
    · exact le_rfl
    · exact hpt z hz h
  -- the mean of the positive part
  have hmean_pos : circleAverage (fun z ↦ max (u z) 0) 0 R ≤ L + K * R ^ p := by
    rw [circleAverage_congr_codiscreteWithin hcod hRpos.ne']
    refine (circleAverage_mono hφ_int hψ_int hφ_le).trans ?_
    have h1 : CircleIntegrable (fun z ↦ L + Real.posLog ‖P₀ z‖) 0 R :=
      (circleIntegrable_const L 0 R).add hmero.circleIntegrable_posLog_norm
    have hψ_eq : ψ = (fun z ↦ L + Real.posLog ‖P₀ z‖) - fun z ↦ Real.log ‖P₀ z‖ := by
      funext z; simp [hψ_def]
    rw [hψ_eq, circleAverage_sub h1 hmero.circleIntegrable_log_norm]
    have h2 : (fun z ↦ L + Real.posLog ‖P₀ z‖) = (fun _ ↦ L) + fun z ↦ Real.posLog ‖P₀ z‖ := by
      funext z; simp
    rw [h2, circleAverage_add (circleIntegrable_const L 0 R) hmero.circleIntegrable_posLog_norm,
      circleAverage_const]
    have h3 := circleAverage_posLog_norm_le hP₀ hK hp hPgrowth hRpos
    have h4 := circleAverage_log_norm_nonneg hP₀ hP₀0 hRpos
    linarith
  -- assemble via `|x| = 2 max x 0 − x` and the mean value property
  have habs : (fun z ↦ |(H z).re|) = (2 : ℝ) • (fun z ↦ max (u z) 0) - u := by
    funext z
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hu_def]
    exact abs_eq_two_mul_max_sub _
  rw [habs, circleAverage_sub (hmax_int.const_smul (a := (2 : ℝ))) hu_int, circleAverage_smul,
    smul_eq_mul, hu_def, circleAverage_re_eq hH]
  have h5 : -(H 0).re ≤ |(H 0).re| := neg_le_abs _
  have h6 : L + K * R ^ p = Real.log A + (B + K) * R ^ p := by rw [hL_def]; ring
  linarith

end DBN

end -- Solutions.DBNPort.DBNHadamardMean

section -- Solutions.DBNPort.DBNHadamardLinear
/-
Provenance: ported from DrMurphyIsIn/qrh-debruijn-newman
(https://github.com/DrMurphyIsIn/qrh-debruijn-newman),
commit b96cb435c739ef83a541b92e5f9cb53793bb0db7, file lean/dbn/DBNHadamardLinear.lean,
which copies it byte-identically from DrMurphyIsIn/Arda (https://github.com/DrMurphyIsIn/Arda),
commit 9d224adfad0b78708dbcc4ab67d451e4b4bda859, file telperion/examples/dbn/lean/DBNHadamardLinear.lean.
Author: Peter W. Murphy.
Licensed under the Apache License, Version 2.0 (https://www.apache.org/licenses/LICENSE-2.0);
see LICENSE and NOTICE in this repository.

Modified in this repository (Apache-2.0, section 4(b)): build options added; the proof of
`continuousOn_poissonKernel_zero` repaired for a newer Mathlib.
No statement of a kept declaration was changed. The original header below is kept verbatim; it may
mention declarations or files that this port does not include.
-/
/-
  DBNHadamardLinear -- obligation L3e of telperion/docs/HADAMARD_PLAN_2026-09-23.md: an entire
  function `H` whose real part has circle averages `circleAverage |Re H| 0 R ≤ K R^p + K'` with
  `p < 2` is a polynomial of degree at most one.

  This is the "Borel-Caratheodory in the mean" step of the Hadamard factorisation: the classical
  statement needs a POINTWISE bound `Re H ≤ M(R)` on the circle, which the canonical product
  cannot provide near its zeros; instead the Poisson formula for the harmonic function `Re H`
  turns a bound on the circle AVERAGE of `|Re H|` on `|z| = R` into a pointwise bound on
  `|z| < R/2` (the Poisson kernel is at most `3` there).  Then Mathlib's Borel-Caratheodory bounds
  `‖H‖` on `|z| ≤ R/4`, two Cauchy estimates bound `‖H''‖` on `|z| ≤ R/16` by `O(R^{p-2})`, and
  `p < 2` kills `H''`.

  Pure Mathlib; the file mentions nothing about `Φ`, `H_t`, zeta or the de Bruijn flow.
  Nothing here proves RH.  conjecture1_proved = False.
-/

set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000

open Real Metric Filter Topology

namespace DBN

/-! ### Step 1: the Poisson kernel on `|z| = R` is at most `3` for `|w| < R/2` -/

/-- Upper bound for the Poisson kernel of the disc of radius `R` about `0`. -/
lemma poissonKernel_zero_le {w z : ℂ} {R : ℝ} (hz : z ∈ sphere (0 : ℂ) R) (hw : w ∈ ball (0 : ℂ) R) :
    poissonKernel 0 w z ≤ (R + ‖w‖) / (R - ‖w‖) := by
  have h := re_herglotzRieszKernel_le hz hw
  rw [poissonKernel_eq_re_herglotzRieszKernel, Function.comp_apply, herglotzRieszKernel_def]
  simpa using h

/-- The Poisson kernel is nonnegative on the circle. -/
lemma poissonKernel_zero_nonneg {w z : ℂ} {R : ℝ} (hz : z ∈ sphere (0 : ℂ) R)
    (hw : w ∈ ball (0 : ℂ) R) : 0 ≤ poissonKernel 0 w z := by
  have h := le_re_herglotzRieszKernel hz hw
  rw [poissonKernel_eq_re_herglotzRieszKernel, Function.comp_apply, herglotzRieszKernel_def]
  have hR : 0 < R := pos_of_mem_ball hw
  have hwR : ‖w‖ < R := mem_ball_zero_iff.mp hw
  refine le_trans ?_ (by simpa using h)
  have := norm_nonneg w
  exact div_nonneg (by linarith) (by linarith)

/-- For `‖w‖ < R/2` the Poisson kernel on `|z| = R` is at most `3`. -/
lemma poissonKernel_zero_le_three {w z : ℂ} {R : ℝ} (hz : z ∈ sphere (0 : ℂ) R)
    (hw : ‖w‖ < R / 2) (hR : 0 < R) : poissonKernel 0 w z ≤ 3 := by
  have hwb : w ∈ ball (0 : ℂ) R := mem_ball_zero_iff.mpr (by linarith)
  refine (poissonKernel_zero_le hz hwb).trans ?_
  rw [div_le_iff₀ (by linarith)]
  linarith

/-- The Poisson kernel `poissonKernel 0 w` is continuous on the circle `|z| = R` when `‖w‖ < R`. -/
lemma continuousOn_poissonKernel_zero {w : ℂ} {R : ℝ} (hw : ‖w‖ < R) :
    ContinuousOn (poissonKernel 0 w) (sphere (0 : ℂ) |R|) := by
  intro z hz
  apply ContinuousAt.continuousWithinAt
  have hzR : ‖z‖ = |R| := by simpa using hz
  have hne : z - 0 - (w - 0) ≠ 0 := by
    intro h
    have : z = w := by simpa [sub_eq_zero] using h
    rw [this] at hzR
    have := le_abs_self R
    linarith
  show ContinuousAt (fun z : ℂ => (‖z - 0‖ ^ 2 - ‖w - 0‖ ^ 2) / ‖(z - 0) - (w - 0)‖ ^ 2) z
  have hn : ‖z - 0 - (w - 0)‖ ^ 2 ≠ 0 := pow_ne_zero _ (norm_ne_zero_iff.mpr hne)
  have h1 : Continuous (fun z : ℂ => ‖z - 0‖ ^ 2 - ‖w - 0‖ ^ 2) := by fun_prop
  have h2 : Continuous (fun z : ℂ => ‖z - 0 - (w - 0)‖ ^ 2) := by fun_prop
  exact h1.continuousAt.div h2.continuousAt hn

/-- **Poisson bound in the mean.**  For entire `H`, `R > 0` and `‖w‖ < R/2`,
`|Re H w| ≤ 3 · circleAverage |Re H| 0 R`. -/
lemma abs_re_le_three_mul_circleAverage {H : ℂ → ℂ} (hH : Differentiable ℂ H) {R : ℝ}
    (hR : 0 < R) {w : ℂ} (hw : ‖w‖ < R / 2) :
    |(H w).re| ≤ 3 * circleAverage (fun z ↦ |(H z).re|) 0 R := by
  set u : ℂ → ℝ := fun z ↦ (H z).re with hu
  have hharm : InnerProductSpace.HarmonicOnNhd u (closedBall (0 : ℂ) R) :=
    fun x _ ↦ (hH.analyticAt x).harmonicAt_re
  have hwb : w ∈ ball (0 : ℂ) R := mem_ball_zero_iff.mpr (by linarith)
  have hP := hharm.circleAverage_poissonKernel_smul hwb
  have hwR : ‖w‖ < R := by linarith
  have habsR : |R| = R := abs_of_pos hR
  have hcont_u : ContinuousOn u (sphere (0 : ℂ) |R|) :=
    (Complex.continuous_re.comp hH.continuous).continuousOn
  have h1 : CircleIntegrable |poissonKernel 0 w • u| 0 R := by
    apply ContinuousOn.circleIntegrable'
    exact ((continuousOn_poissonKernel_zero hwR).smul hcont_u).abs
  have h2 : CircleIntegrable (fun z ↦ (3 : ℝ) * |u z|) 0 R := by
    apply ContinuousOn.circleIntegrable'
    exact continuousOn_const.mul hcont_u.abs
  calc |u w| = |circleAverage (poissonKernel 0 w • u) 0 R| := by rw [hP]
    _ ≤ circleAverage |poissonKernel 0 w • u| 0 R := abs_circleAverage_le_circleAverage_abs
    _ ≤ circleAverage (fun z ↦ (3 : ℝ) * |u z|) 0 R := by
        refine circleAverage_mono h1 h2 fun z hz ↦ ?_
        rw [habsR] at hz
        have hk0 := poissonKernel_zero_nonneg hz hwb
        show |poissonKernel 0 w z * u z| ≤ 3 * |u z|
        rw [abs_mul, abs_of_nonneg hk0]
        exact mul_le_mul_of_nonneg_right (poissonKernel_zero_le_three hz hw hR) (abs_nonneg _)
    _ = 3 * circleAverage (fun z ↦ |u z|) 0 R := by
        rw [show (fun z ↦ (3 : ℝ) * |u z|) = fun z ↦ (3 : ℝ) • |u z| from rfl,
          circleAverage_fun_smul, smul_eq_mul]

/-! ### Step 2: Borel-Caratheodory on `|z| ≤ r/2` -/

/-- Borel-Caratheodory specialised: `Re H ≤ M` on `‖w‖ < r` gives `‖H z‖ ≤ 2M + 3‖H 0‖` on
`‖z‖ ≤ r/2`. -/
lemma norm_le_of_re_le {H : ℂ → ℂ} (hH : Differentiable ℂ H) {r M : ℝ} (hr : 0 < r) (hM : 0 < M)
    (hre : ∀ w : ℂ, ‖w‖ < r → (H w).re ≤ M) {z : ℂ} (hz : ‖z‖ ≤ r / 2) :
    ‖H z‖ ≤ 2 * M + 3 * ‖H 0‖ := by
  have hzb : z ∈ ball (0 : ℂ) r := mem_ball_zero_iff.mpr (by linarith)
  have hmaps : Set.MapsTo H (ball 0 r) {z | z.re ≤ M} := fun w hw ↦ hre w (mem_ball_zero_iff.mp hw)
  have hbc := Complex.borelCaratheodory hM hH.differentiableOn hmaps hr hzb
  have hden : r / 2 ≤ r - ‖z‖ := by linarith
  have hden' : 0 < r - ‖z‖ := by linarith
  have hz0 : 0 ≤ ‖z‖ := norm_nonneg _
  have e1 : 2 * M * ‖z‖ / (r - ‖z‖) ≤ 2 * M := by
    rw [div_le_iff₀ hden']
    nlinarith
  have e2 : ‖H 0‖ * (r + ‖z‖) / (r - ‖z‖) ≤ 3 * ‖H 0‖ := by
    rw [div_le_iff₀ hden']
    nlinarith [norm_nonneg (H 0)]
  linarith

/-! ### Step 3: two Cauchy estimates -/

/-- Cauchy estimate for an entire function on a sphere. -/
lemma norm_deriv_le_of_forall_sphere {G : ℂ → ℂ} (hG : Differentiable ℂ G) {c : ℂ} {r C : ℝ}
    (hr : 0 < r) (hC : ∀ z ∈ sphere c r, ‖G z‖ ≤ C) : ‖deriv G c‖ ≤ C / r :=
  Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hr hG.diffContOnCl hC

/-- Two Cauchy estimates: a bound `M₁` for `‖H‖` on `‖z‖ ≤ R/4` gives
`‖H'' w‖ ≤ M₁ / (R/16) / (R/16)` for `‖w‖ ≤ R/16`. -/
lemma norm_deriv_deriv_le {H : ℂ → ℂ} (hH : Differentiable ℂ H) {R M₁ : ℝ} (hR : 0 < R)
    (hM₁ : ∀ z : ℂ, ‖z‖ ≤ R / 4 → ‖H z‖ ≤ M₁) {w : ℂ} (hw : ‖w‖ ≤ R / 16) :
    ‖deriv (deriv H) w‖ ≤ M₁ / (R / 16) / (R / 16) := by
  have hr : 0 < R / 16 := by positivity
  apply norm_deriv_le_of_forall_sphere hH.deriv hr
  intro z hz
  rw [mem_sphere_iff_norm] at hz
  have hzn : ‖z‖ ≤ R / 8 := by
    calc ‖z‖ = ‖(z - w) + w‖ := by ring_nf
      _ ≤ ‖z - w‖ + ‖w‖ := norm_add_le _ _
      _ ≤ R / 8 := by rw [hz]; linarith
  apply norm_deriv_le_of_forall_sphere hH hr
  intro ζ hζ
  rw [mem_sphere_iff_norm] at hζ
  apply hM₁
  calc ‖ζ‖ = ‖(ζ - z) + z‖ := by ring_nf
    _ ≤ ‖ζ - z‖ + ‖z‖ := norm_add_le _ _
    _ ≤ R / 4 := by rw [hζ]; linarith

/-! ### Step 4: the main theorem -/

/-- **L3e.**  An entire function whose real part satisfies
`circleAverage |Re H| 0 R ≤ K R^p + K'` for all `R ≥ 1`, with `p < 2`, is affine linear. -/
theorem eq_linear_of_circleAverage_abs_re_le {H : ℂ → ℂ} (hH : Differentiable ℂ H)
    {K K' p : ℝ} (hp : p < 2)
    (hbound : ∀ R : ℝ, 1 ≤ R → circleAverage (fun z ↦ |(H z).re|) 0 R ≤ K * R ^ p + K') :
    ∃ a b : ℂ, ∀ z, H z = a + b * z := by
  -- normalise the exponent and the constants
  set q : ℝ := max p 0 with hq
  have hq0 : 0 ≤ q := le_max_right _ _
  have hq2 : q < 2 := max_lt hp (by norm_num)
  set C₀ : ℝ := 6 * |K| + 6 * |K'| + 2 + 3 * ‖H 0‖ with hC₀
  have hC₀nn : 0 ≤ C₀ := by positivity
  -- the key bound: `‖H'' w‖ ≤ 256 C₀ R^(q-2)` for `R ≥ max 1 (16 ‖w‖)`
  have key : ∀ w : ℂ, ∀ R : ℝ, 1 ≤ R → 16 * ‖w‖ ≤ R →
      ‖deriv (deriv H) w‖ ≤ 256 * C₀ * R ^ (q - 2) := by
    intro w R hR1 hRw
    have hR : 0 < R := by linarith
    have hRp : 0 ≤ R ^ p := Real.rpow_nonneg hR.le p
    have hpq : R ^ p ≤ R ^ q := Real.rpow_le_rpow_of_exponent_le hR1 (le_max_left _ _)
    have h1q : 1 ≤ R ^ q := Real.one_le_rpow hR1 hq0
    set M : ℝ := 3 * (|K| * R ^ p + |K'|) + 1 with hM
    have hMpos : 0 < M := by positivity
    -- pointwise bound on `Re H` in `‖w‖ < R/2` from the mean bound (Poisson)
    have hre : ∀ w : ℂ, ‖w‖ < R / 2 → (H w).re ≤ M := by
      intro w hw
      calc (H w).re ≤ |(H w).re| := le_abs_self _
        _ ≤ 3 * circleAverage (fun z ↦ |(H z).re|) 0 R :=
            abs_re_le_three_mul_circleAverage hH hR hw
        _ ≤ 3 * (K * R ^ p + K') := by gcongr; exact hbound R hR1
        _ ≤ 3 * (|K| * R ^ p + |K'|) := by
            gcongr <;> exact le_abs_self _
        _ ≤ M := by rw [hM]; linarith
    -- Borel-Caratheodory: `‖H‖ ≤ M₁` on `‖z‖ ≤ R/2 ⊇ ‖z‖ ≤ R/4`
    set M₁ : ℝ := 2 * M + 3 * ‖H 0‖ with hM₁
    have hHle : ∀ z : ℂ, ‖z‖ ≤ R / 4 → ‖H z‖ ≤ M₁ :=
      fun z hz ↦ norm_le_of_re_le hH (by positivity : 0 < R / 2) hMpos hre (by linarith)
    -- two Cauchy estimates
    have hw16 : ‖w‖ ≤ R / 16 := by linarith
    have h2 := norm_deriv_deriv_le hH hR hHle hw16
    -- arithmetic: `M₁ ≤ C₀ R^q` and `M₁ / (R/16) / (R/16) = 256 M₁ / R²`
    have hM₁le : M₁ ≤ C₀ * R ^ q := by
      rw [hM₁, hM, hC₀]
      have e1 : |K| * R ^ p ≤ |K| * R ^ q := mul_le_mul_of_nonneg_left hpq (abs_nonneg _)
      have e2 : |K'| ≤ |K'| * R ^ q := le_mul_of_one_le_right (abs_nonneg _) h1q
      have e3 : ‖H 0‖ ≤ ‖H 0‖ * R ^ q := le_mul_of_one_le_right (norm_nonneg _) h1q
      have e4 : (6 * |K| + 6 * |K'| + 2 + 3 * ‖H 0‖) * R ^ q
          = 6 * (|K| * R ^ q) + 6 * (|K'| * R ^ q) + 2 * R ^ q + 3 * (‖H 0‖ * R ^ q) := by ring
      rw [e4]
      linarith
    have hRq : R ^ (q - 2) = R ^ q / R ^ 2 := by
      rw [Real.rpow_sub hR, Real.rpow_two]
    calc ‖deriv (deriv H) w‖ ≤ M₁ / (R / 16) / (R / 16) := h2
      _ = 256 * M₁ / R ^ 2 := by field_simp; ring
      _ ≤ 256 * (C₀ * R ^ q) / R ^ 2 := by gcongr
      _ = 256 * C₀ * R ^ (q - 2) := by rw [hRq]; ring
  -- `H'' = 0` everywhere: the bound tends to `0` as `R → ∞`
  have hdd : ∀ w : ℂ, deriv (deriv H) w = 0 := by
    intro w
    have hlim : Tendsto (fun R : ℝ ↦ 256 * C₀ * R ^ (q - 2)) atTop (𝓝 0) := by
      have h := (tendsto_rpow_neg_atTop (y := 2 - q) (by linarith)).const_mul (256 * C₀)
      rw [mul_zero] at h
      refine h.congr fun R ↦ ?_
      simp only [neg_sub]
    have hev : ∀ᶠ R : ℝ in atTop, ‖deriv (deriv H) w‖ ≤ 256 * C₀ * R ^ (q - 2) := by
      filter_upwards [eventually_ge_atTop (max 1 (16 * ‖w‖))] with R hR
      exact key w R (le_trans (le_max_left _ _) hR) (le_trans (le_max_right _ _) hR)
    have : ‖deriv (deriv H) w‖ ≤ 0 := ge_of_tendsto hlim hev
    exact norm_le_zero_iff.mp this
  -- `H'` is constant, hence `H` is affine
  have hH' : Differentiable ℂ (deriv H) := hH.deriv
  have hconst := is_const_of_deriv_eq_zero hH' hdd
  set b : ℂ := deriv H 0 with hb
  have hderiv : ∀ z, deriv H z = b := fun z ↦ hconst z 0
  set G : ℂ → ℂ := fun z ↦ H z - b * z with hG
  have hGdiff : Differentiable ℂ G := hH.sub (differentiable_id.const_mul b)
  have hGderiv : ∀ z, deriv G z = 0 := by
    intro z
    have h : HasDerivAt G (deriv H z - b * 1) z :=
      (hH z).hasDerivAt.sub ((hasDerivAt_id z).const_mul b)
    rw [h.deriv, hderiv z]; ring
  have hGconst := is_const_of_deriv_eq_zero hGdiff hGderiv
  refine ⟨H 0, b, fun z ↦ ?_⟩
  have := hGconst z 0
  simp only [hG, mul_zero, sub_zero] at this
  linear_combination this

end DBN

end -- Solutions.DBNPort.DBNHadamardLinear

section -- Solutions.DBNPort.DBNHadamard
/-
Provenance: ported from DrMurphyIsIn/qrh-debruijn-newman
(https://github.com/DrMurphyIsIn/qrh-debruijn-newman),
commit b96cb435c739ef83a541b92e5f9cb53793bb0db7, file lean/dbn/DBNHadamard.lean,
which copies it byte-identically from DrMurphyIsIn/Arda (https://github.com/DrMurphyIsIn/Arda),
commit 9d224adfad0b78708dbcc4ab67d451e4b4bda859, file telperion/examples/dbn/lean/DBNHadamard.lean.
Author: Peter W. Murphy.
Licensed under the Apache License, Version 2.0 (https://www.apache.org/licenses/LICENSE-2.0);
see LICENSE and NOTICE in this repository.

Modified in this repository (Apache-2.0, section 4(b)): import paths renamed; build options added.
No statement of a kept declaration was changed. The original header below is kept verbatim; it may
mention declarations or files that this port does not include.
-/
/-
  DBNHadamard -- the Hadamard factorisation of an even entire function of order `< 2`
  (Route C / C3, obligation L3 of telperion/docs/DESIGN_RH_dbn_debruijn_real_zeros_2026-09-22.md;
  plan telperion/docs/HADAMARD_PLAN_2026-09-23.md).

  **Theorem** (`evenHadamardData_of_order_lt_two`).  Let `f` be entire, even, not identically
  zero, with `‖f z‖ ≤ A exp(B ‖z‖^ρ)` for some `0 < ρ < 2`.  Then `f` carries abstract even
  Hadamard data (`DBNStep.EvenHadamardData`): there are `c : ℂ`, `m : ℕ` and `τ : ℕ → ℂ` with

      f z = lim_n c · z^{2m} · ∏_{k<n} (1 − z² τ_k²)      for every `z`.

  The route is the genus-zero Hadamard theorem in the variable `z²`, assembled from four
  Mathlib-only modules:

    * `DBNHadamardCount`   (L3a) Jensen's inequality ⇒ `Σ ord_s(f) ‖s‖^{-p} < ∞` for `p > ρ`;
    * `DBNHadamardProduct` (L3b) the even canonical product `P₀ z = ∏' k, (1 − z² τ_k²)`: entire,
      `P₀ 0 = 1`, growth `log ‖P₀ z‖ ≤ K ‖z‖^p`, zeros and multiplicities;
    * `DBNHadamardMean`    (L3c/L3d) `g = exp ∘ H` for the zero-free quotient, and the estimate
      `circleAverage |Re H| 0 R ≤ 2 (log A + (B + K) R^p) + |Re H 0|`.  The classical
      minimum-modulus step for `P₀` is REPLACED by Jensen's formula in the mean
      (`circleAverage (log ‖P₀‖) ≥ 0`), so no exceptional circles are needed;
    * `DBNHadamardLinear`  (L3e) Poisson + Borel-Carathéodory + Cauchy ⇒ `H` is affine.

  This module supplies the bookkeeping that is specific to EVEN functions and to the
  ℕ-indexed shape of `EvenHadamardData`: orders at `±s` agree and the order at `0` is even
  (`analyticOrderAt_neg_of_even`, `even_analyticOrderNatAt_zero`); one representative per pair
  `±s` (`IsRep`), listed with multiplicity as a sequence `τ` (`repSeq`); the quotient
  `f / (z^{2m} P₀)` is entire and zero-free via meromorphic normal forms (`exists_quotient`);
  evenness kills the linear term of `H`.

  WHAT IS NOT HERE: nothing about the location of zeros; nothing about `Φ`, `H_t` or the
  approximants (that is `DBNHadamardApprox`).  Nothing here proves RH.
  conjecture1_proved = False.
-/

set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000

open Set Filter Topology Real

namespace DBN

variable {f : ℂ → ℂ}

/-! ### Orders of an even function -/

/-- The analytic order of an even function at `-z` equals its order at `z`. -/
lemma analyticOrderAt_neg_of_even (heven : ∀ z, f (-z) = f z) (z : ℂ) :
    analyticOrderAt f (-z) = analyticOrderAt f z := by
  have h := analyticOrderAt_comp_of_deriv_ne_zero (f := f) (g := fun w : ℂ ↦ -w) (z₀ := z)
    analyticAt_id.neg (by
      rw [show (fun w : ℂ ↦ -w) = Neg.neg from rfl, deriv_neg]
      exact neg_ne_zero.mpr one_ne_zero)
  have hfe : (f ∘ fun w : ℂ ↦ -w) = f := funext heven
  rw [hfe] at h
  exact h.symm

lemma analyticOrderNatAt_neg_of_even (heven : ∀ z, f (-z) = f z) (z : ℂ) :
    analyticOrderNatAt f (-z) = analyticOrderNatAt f z := by
  simp only [analyticOrderNatAt, analyticOrderAt_neg_of_even heven]

/-- The order at the origin of an even entire function (not identically zero) is even. -/
lemma even_analyticOrderNatAt_zero (hf : Differentiable ℂ f) (heven : ∀ z, f (-z) = f z)
    (hne : ∃ z, f z ≠ 0) : Even (analyticOrderNatAt f 0) := by
  set n := analyticOrderNatAt f 0 with hn
  have hfin := analyticOrderAt_ne_top_of_entire hf hne 0
  have hord : analyticOrderAt f 0 = n := by
    rw [hn, analyticOrderNatAt, ENat.natCast_toNat hfin]
  obtain ⟨g, hg, hg0, hfg⟩ := (hf.analyticAt 0).analyticOrderAt_eq_natCast.mp hord
  have hfg' : ∀ᶠ z in 𝓝 (0 : ℂ), f (-z) = (-z - 0) ^ n • g (-z) := by
    have ht : Tendsto (fun z : ℂ ↦ -z) (𝓝 0) (𝓝 0) := by
      simpa using (continuous_neg.tendsto (0 : ℂ))
    exact ht.eventually hfg
  set φ : ℂ → ℂ := fun z ↦ g z - (-1) ^ n * g (-z) with hφ_def
  have hφ : ∀ᶠ z in 𝓝[≠] (0 : ℂ), φ z = 0 := by
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds hfg, nhdsWithin_le_nhds hfg']
      with z hz h1 h2
    have hz' : z ≠ 0 := hz
    have hnp : (-z - 0) ^ n = (-1) ^ n * z ^ n := by
      rw [sub_zero, neg_eq_neg_one_mul, mul_pow]
    have e := heven z
    rw [h2, h1, hnp] at e
    simp only [sub_zero, smul_eq_mul] at e
    have : z ^ n * φ z = 0 := by
      simp only [hφ_def]
      linear_combination -e
    exact (mul_eq_zero.mp this).resolve_left (pow_ne_zero n hz')
  have hc : ContinuousAt φ 0 := by
    have h1 : ContinuousAt (fun z : ℂ ↦ g (-z)) 0 := by
      have : ContinuousAt g (-(0 : ℂ)) := by simpa using hg.continuousAt
      exact this.comp continuous_neg.continuousAt
    exact hg.continuousAt.sub (continuousAt_const.mul h1)
  have h0 : φ 0 = 0 := by
    have t1 : Tendsto φ (𝓝[≠] 0) (𝓝 (φ 0)) := hc.tendsto.mono_left nhdsWithin_le_nhds
    have t2 : Tendsto φ (𝓝[≠] 0) (𝓝 0) :=
      tendsto_const_nhds.congr' (hφ.mono fun z hz ↦ hz.symm)
    exact tendsto_nhds_unique t1 t2
  simp only [hφ_def, neg_zero] at h0
  have h1 : (1 - (-1) ^ n) * g 0 = 0 := by linear_combination h0
  have h2 : (-1 : ℂ) ^ n = 1 := by
    have := (mul_eq_zero.mp h1).resolve_right hg0
    linear_combination -this
  rcases Nat.even_or_odd n with hev | hodd
  · exact hev
  · rw [hodd.neg_one_pow] at h2
    norm_num at h2

/-! ### Representatives of `±` pairs -/

/-- `s` is the chosen representative of the pair `{s, -s}`: `re s > 0`, or `re s = 0` and
`im s > 0`. -/
def IsRep (s : ℂ) : Prop := 0 < s.re ∨ (s.re = 0 ∧ 0 < s.im)

lemma isRep_or_isRep_neg {s : ℂ} (hs : s ≠ 0) : IsRep s ∨ IsRep (-s) := by
  unfold IsRep
  simp only [Complex.neg_re, Complex.neg_im]
  rcases lt_trichotomy s.re 0 with h | h | h
  · right; left; linarith
  · rcases lt_trichotomy s.im 0 with h' | h' | h'
    · right; right; exact ⟨by linarith, by linarith⟩
    · exact absurd (Complex.ext h h') hs
    · left; right; exact ⟨h, h'⟩
  · left; left; exact h

lemma not_isRep_neg_of_isRep {s : ℂ} (h : IsRep s) : ¬ IsRep (-s) := by
  unfold IsRep at *
  simp only [Complex.neg_re, Complex.neg_im]
  rintro (h' | ⟨h1', h2'⟩) <;> rcases h with h | ⟨h1, h2⟩ <;> linarith

/-- The representative zeros of `f`: zeros `s ≠ 0` with `IsRep s`. -/
abbrev RepZero (f : ℂ → ℂ) : Type := {s : ℂ // f s = 0 ∧ s ≠ 0 ∧ IsRep s}

/-- The representative zeros of `f` listed with multiplicity. -/
abbrev ZeroIdx (f : ℂ → ℂ) : Type := Σ s : RepZero f, Fin (analyticOrderNatAt f s.1)

/-- L3a transported to the index type `ZeroIdx f`. -/
lemma summable_zeroIdx_rpow (hf : Differentiable ℂ f) (hne : ∃ z, f z ≠ 0)
    {A B ρ p : ℝ} (hA : 1 ≤ A) (hB : 0 ≤ B) (hρ : 0 < ρ) (hp : ρ < p)
    (hgrowth : ∀ z, ‖f z‖ ≤ A * Real.exp (B * ‖z‖ ^ ρ)) :
    Summable (fun t : ZeroIdx f ↦ ‖(t.1.1 : ℂ)‖ ^ (-p)) := by
  have h1 := summable_zero_multiplicity_rpow hf hne hA hB hρ hp hgrowth
  have h2 : Summable (fun s : RepZero f ↦
      (analyticOrderNatAt f s.1 : ℝ) * ‖(s.1 : ℂ)‖ ^ (-p)) := by
    have := h1.comp_injective
      (i := fun s : RepZero f ↦ (⟨s.1, s.2.1, s.2.2.1⟩ : {s : ℂ // f s = 0 ∧ s ≠ 0}))
      (fun a b hab ↦ by
        apply Subtype.ext
        have := congrArg Subtype.val hab
        simpa using this)
    exact this
  rw [summable_sigma_of_nonneg (fun t ↦ Real.rpow_nonneg (norm_nonneg _) _)]
  refine ⟨fun s ↦ (hasSum_fintype _).summable, ?_⟩
  convert h2 using 1
  funext s
  simp only [tsum_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

lemma countable_zeroIdx_of_summable {p : ℝ}
    (h : Summable (fun t : ZeroIdx f ↦ ‖(t.1.1 : ℂ)‖ ^ (-p))) : Countable (ZeroIdx f) := by
  have h' := h.toNNReal.countable_support_nnreal
  have hsupp : Function.support (fun t : ZeroIdx f ↦ (‖(t.1.1 : ℂ)‖ ^ (-p)).toNNReal) = univ := by
    ext t
    simp only [Function.mem_support, mem_univ, iff_true, ne_eq, Real.toNNReal_eq_zero, not_le]
    exact Real.rpow_pos_of_pos (norm_pos_iff.mpr t.1.2.2.1) _
  rw [hsupp] at h'
  exact Set.countable_univ_iff.mp h'

/-! ### The sequence of reciprocal representative zeros -/

/-- The sequence `τ`: `τ (e t) = (s_t)⁻¹` for an injection `e : ZeroIdx f → ℕ`, and `τ n = 0`
(a trivial factor) off the range of `e`. -/
noncomputable def repSeq (e : ZeroIdx f → ℕ) : ℕ → ℂ :=
  Function.extend e (fun t ↦ ((t.1.1 : ℂ))⁻¹) 0

lemma repSeq_apply {e : ZeroIdx f → ℕ} (he : Function.Injective e) (t : ZeroIdx f) :
    repSeq e (e t) = ((t.1.1 : ℂ))⁻¹ :=
  he.extend_apply _ _ _

lemma repSeq_of_notMem_range {e : ZeroIdx f → ℕ} {n : ℕ} (h : n ∉ range e) : repSeq e n = 0 := by
  unfold repSeq
  rw [Function.extend_apply' _ _ _ (by simpa [Set.mem_range] using h)]
  rfl

lemma summable_repSeq_rpow {e : ZeroIdx f → ℕ} (he : Function.Injective e) {q : ℝ} (hq : q ≠ 0)
    (h : Summable (fun t : ZeroIdx f ↦ ‖(t.1.1 : ℂ)‖ ^ (-q))) :
    Summable (fun k ↦ ‖repSeq e k‖ ^ q) := by
  rw [← he.summable_iff (f := fun k ↦ ‖repSeq e k‖ ^ q)]
  · convert h using 1
    funext t
    simp only [Function.comp, repSeq_apply he, norm_inv, Real.inv_rpow (norm_nonneg _),
      Real.rpow_neg (norm_nonneg _)]
  · intro k hk
    simp [repSeq_of_notMem_range hk, Real.zero_rpow hq]

/-- The number of `k` with `z² τ_k² = 1` is the order of `f` at `z` (for `z ≠ 0`). -/
lemma ncard_factor_eq_analyticOrderNatAt (heven : ∀ z, f (-z) = f z) {e : ZeroIdx f → ℕ} (he : Function.Injective e) {z : ℂ} (hz : z ≠ 0) :
    {k | z ^ 2 * repSeq e k ^ 2 = 1}.ncard = analyticOrderNatAt f z := by
  -- Step 1: the set is the image under `e` of `{t | s_t² = z²}`.
  have hset : {k | z ^ 2 * repSeq e k ^ 2 = 1} = e '' {t : ZeroIdx f | (t.1.1 : ℂ) ^ 2 = z ^ 2} := by
    ext k
    simp only [mem_ofPred_eq, mem_image]
    constructor
    · intro hk
      have hk' : k ∈ range e := by
        by_contra hk'
        rw [repSeq_of_notMem_range hk'] at hk
        simp at hk
      obtain ⟨t, rfl⟩ := hk'
      refine ⟨t, ?_, rfl⟩
      rw [repSeq_apply he, inv_pow, mul_inv_eq_one₀ (pow_ne_zero _ t.1.2.2.1)] at hk
      exact hk.symm
    · rintro ⟨t, ht, rfl⟩
      rw [repSeq_apply he, inv_pow, mul_inv_eq_one₀ (pow_ne_zero _ t.1.2.2.1)]
      exact ht.symm
  rw [hset, Set.ncard_image_of_injective _ he]
  -- Step 2: compute the cardinality of `{t | s_t² = z²}`.
  by_cases hfz : f z = 0
  · -- the representative of the pair `±z`
    obtain ⟨r, hr, hrz⟩ : ∃ r : ℂ, IsRep r ∧ (r = z ∨ r = -z) := by
      rcases isRep_or_isRep_neg hz with h | h
      · exact ⟨z, h, Or.inl rfl⟩
      · exact ⟨-z, h, Or.inr rfl⟩
    have hfr : f r = 0 := by rcases hrz with rfl | rfl <;> simp [heven, hfz]
    have hr0 : r ≠ 0 := by rcases hrz with rfl | rfl <;> simpa using hz
    obtain ⟨r₀, hr₀⟩ : ∃ r₀ : RepZero f, (r₀.1 : ℂ) = r := ⟨⟨r, hfr, hr0, hr⟩, rfl⟩
    have hrepz : analyticOrderNatAt f r = analyticOrderNatAt f z := by
      rcases hrz with rfl | rfl
      · rfl
      · exact analyticOrderNatAt_neg_of_even heven z
    have hsq : r ^ 2 = z ^ 2 := by rcases hrz with rfl | rfl <;> simp
    have hset2 : {t : ZeroIdx f | (t.1.1 : ℂ) ^ 2 = z ^ 2}
        = range (fun i : Fin (analyticOrderNatAt f r₀.1) ↦ (⟨r₀, i⟩ : ZeroIdx f)) := by
      ext ⟨s, i⟩
      simp only [mem_ofPred_eq, mem_range]
      constructor
      · intro hs
        -- `s = ±z` and `s` is a representative, so `s = r`
        have hs' : (s.1 : ℂ) = r := by
          rcases sq_eq_sq_iff_eq_or_eq_neg.mp hs with h | h <;> rcases hrz with rfl | rfl
          · exact h
          · have := not_isRep_neg_of_isRep s.2.2.2
            rw [h] at this
            exact absurd hr this
          · have := s.2.2.2
            rw [h] at this
            exact absurd this (not_isRep_neg_of_isRep hr)
          · exact h
        have hsr : s = r₀ := Subtype.ext (hs'.trans hr₀.symm)
        subst hsr
        exact ⟨i, rfl⟩
      · rintro ⟨j, hj⟩
        obtain ⟨h1, h2⟩ := Sigma.mk.inj_iff.mp hj
        subst h1
        rw [hr₀, hsq]
    rw [hset2, Set.ncard_range_of_injective, Nat.card_eq_fintype_card, Fintype.card_fin, hr₀, hrepz]
    intro i j hij
    exact eq_of_heq (Sigma.mk.inj_iff.mp hij).2
  · -- no zero at `±z`: the set is empty and the order is `0`
    have hempty : {t : ZeroIdx f | (t.1.1 : ℂ) ^ 2 = z ^ 2} = ∅ := by
      ext t
      simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false]
      intro ht
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp ht with h | h
      · exact hfz (h ▸ t.1.2.1)
      · exact hfz (by have := t.1.2.1; rw [h, heven] at this; exact this)
    rw [hempty, Set.ncard_empty, analyticOrderNatAt, analyticOrderAt_eq_zero.mpr (Or.inr hfz)]
    rfl

/-! ### The zero-free quotient -/

/-- If two entire functions (not identically zero) have the same orders everywhere, their quotient
is an entire zero-free function `g` with `f = g * P` everywhere. -/
lemma exists_quotient {f P : ℂ → ℂ} (hf : Differentiable ℂ f) (hP : Differentiable ℂ P)
    (hne : ∃ z, f z ≠ 0) (hPne : ∃ z, P z ≠ 0)
    (hord : ∀ z, analyticOrderNatAt P z = analyticOrderNatAt f z) :
    ∃ g : ℂ → ℂ, Differentiable ℂ g ∧ (∀ z, g z ≠ 0) ∧ ∀ z, f z = g z * P z := by
  have hfa : AnalyticOnNhd ℂ f univ := fun z _ ↦ hf.analyticAt z
  have hPa : AnalyticOnNhd ℂ P univ := fun z _ ↦ hP.analyticAt z
  have hmer : MeromorphicOn (f / P) univ := hfa.meromorphicOn.div hPa.meromorphicOn
  set g := toMeromorphicNFOn (f / P) univ with hg_def
  have hNF : MeromorphicNFOn g univ := meromorphicNFOn_toMeromorphicNFOn (f / P) univ
  have hordz : ∀ z, meromorphicOrderAt g z = 0 := by
    intro z
    rw [hg_def, meromorphicOrderAt_toMeromorphicNFOn hmer (mem_univ z),
      meromorphicOrderAt_div (hfa z (mem_univ z)).meromorphicAt (hPa z (mem_univ z)).meromorphicAt,
      (hfa z (mem_univ z)).meromorphicOrderAt_eq, (hPa z (mem_univ z)).meromorphicOrderAt_eq]
    obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.mp (analyticOrderAt_ne_top_of_entire hf hne z)
    obtain ⟨n', hn'⟩ := ENat.ne_top_iff_exists.mp (analyticOrderAt_ne_top_of_entire hP hPne z)
    have hnn : n' = n := by
      have := hord z
      rw [analyticOrderNatAt, analyticOrderNatAt, ← hn, ← hn'] at this
      simpa using this
    subst hnn
    rw [← hn, ← hn']
    simp
  have hga : ∀ z, AnalyticAt ℂ g z := fun z ↦
    (hNF (mem_univ z)).meromorphicOrderAt_nonneg_iff_analyticAt.mp (by rw [hordz z])
  have hgne : ∀ z, g z ≠ 0 := fun z ↦
    (hNF (mem_univ z)).meromorphicOrderAt_eq_zero_iff.mp (hordz z)
  refine ⟨g, fun z ↦ (hga z).differentiableAt, hgne, fun z ↦ ?_⟩
  by_cases hPz : P z = 0
  · have hfz : f z = 0 := by
      have h1 := one_le_analyticOrderNatAt hP hPne hPz
      rw [hord z] at h1
      by_contra hfz
      rw [analyticOrderNatAt, analyticOrderAt_eq_zero.mpr (Or.inr hfz)] at h1
      simp at h1
    rw [hfz, hPz, mul_zero]
  · have hdiv : AnalyticAt ℂ (f / P) z := (hf.analyticAt z).div (hP.analyticAt z) hPz
    have : g z = (f / P) z := by
      rw [hg_def, toMeromorphicNFOn_eq_toMeromorphicNFAt hmer (mem_univ z),
        toMeromorphicNFAt_eq_self.mpr hdiv.meromorphicNFAt]
    rw [this, Pi.div_apply, div_mul_cancel₀ _ hPz]

/-! ### The factorisation theorem -/

/-- **Hadamard factorisation, even genus-zero case.**  An even entire function, not identically
zero, of order `< 2` (`‖f z‖ ≤ A exp(B ‖z‖^ρ)` with `0 < ρ < 2`, `1 ≤ A`, `0 ≤ B`) carries
abstract even Hadamard data: `f z = lim c z^{2m} ∏_{k<n} (1 − z² τ_k²)`. -/
theorem evenHadamardData_of_order_lt_two (hf : Differentiable ℂ f)
    (heven : ∀ z, f (-z) = f z) (hne : ∃ z, f z ≠ 0) {A B ρ : ℝ}
    (hA : 1 ≤ A) (hB : 0 ≤ B) (hρ₀ : 0 < ρ) (hρ : ρ < 2)
    (hgrowth : ∀ z, ‖f z‖ ≤ A * Real.exp (B * ‖z‖ ^ ρ)) : Nonempty (EvenHadamardData f) := by
  set p : ℝ := (ρ + 2) / 2 with hp_def
  have hp0 : 0 < p := by rw [hp_def]; linarith
  have hρp : ρ < p := by rw [hp_def]; linarith
  have hp2 : p < 2 := by rw [hp_def]; linarith
  -- the zeros, with multiplicity, as a sequence
  have hsum_p := summable_zeroIdx_rpow hf hne hA hB hρ₀ hρp hgrowth
  have hsum_2 := summable_zeroIdx_rpow hf hne hA hB hρ₀ hρ hgrowth
  have : Countable (ZeroIdx f) := countable_zeroIdx_of_summable hsum_2
  obtain ⟨e, he⟩ := exists_injective_nat (ZeroIdx f)
  set τ : ℕ → ℂ := repSeq e with hτ_def
  have hτ2 : Summable (fun k ↦ ‖τ k‖ ^ 2) := by
    simpa only [Real.rpow_two] using summable_repSeq_rpow he two_ne_zero hsum_2
  have hτp : Summable (fun k ↦ ‖τ k‖ ^ p) := summable_repSeq_rpow he hp0.ne' hsum_p
  -- the even canonical product and the monomial
  set P₀ : ℂ → ℂ := evenProduct τ with hP₀_def
  have hP₀ : Differentiable ℂ P₀ := differentiable_evenProduct hτ2
  have hP₀0 : P₀ 0 = 1 := evenProduct_zero τ
  obtain ⟨m, hm⟩ := even_analyticOrderNatAt_zero hf heven hne
  set P : ℂ → ℂ := fun z ↦ z ^ (2 * m) * P₀ z with hP_def
  have hP : Differentiable ℂ P := (differentiable_id.pow _).mul hP₀
  have hP₀near : ∀ᶠ z in 𝓝 (0 : ℂ), P₀ z ≠ 0 :=
    hP₀.continuous.continuousAt.eventually_ne (by rw [hP₀0]; exact one_ne_zero)
  have hPne : ∃ z, P z ≠ 0 := by
    obtain ⟨z, hz1, hz2⟩ :=
      ((hP₀near.filter_mono (nhdsWithin_le_nhds (s := {(0 : ℂ)}ᶜ))).and
        eventually_mem_nhdsWithin).exists
    have hz2' : z ≠ 0 := hz2
    exact ⟨z, mul_ne_zero (pow_ne_zero _ hz2') hz1⟩
  have hP₀ne : ∃ z, P₀ z ≠ 0 := ⟨0, by rw [hP₀0]; exact one_ne_zero⟩
  -- `P` has the orders of `f`
  have hord : ∀ z, analyticOrderNatAt P z = analyticOrderNatAt f z := by
    intro z
    have hmon : AnalyticAt ℂ (fun w : ℂ ↦ w ^ (2 * m)) z := analyticAt_id.pow _
    have hmon_fin : analyticOrderAt (fun w : ℂ ↦ w ^ (2 * m)) z ≠ ⊤ :=
      analyticOrderAt_ne_top_of_entire (differentiable_id.pow _) ⟨1, by simp⟩ z
    have hP₀fin : analyticOrderAt P₀ z ≠ ⊤ := analyticOrderAt_ne_top_of_entire hP₀ hP₀ne z
    have hmul := analyticOrderNatAt_mul hmon (hP₀.analyticAt z) hmon_fin hP₀fin
    have hPeq : analyticOrderNatAt P z
        = analyticOrderNatAt ((fun w : ℂ ↦ w ^ (2 * m)) * P₀) z := rfl
    rw [hPeq, hmul]
    rcases eq_or_ne z 0 with rfl | hz
    · have h1 : analyticOrderNatAt (fun w : ℂ ↦ w ^ (2 * m)) 0 = 2 * m := by
        have : (fun w : ℂ ↦ w ^ (2 * m)) = (fun w : ℂ ↦ w - 0) ^ (2 * m) := by
          funext w; simp
        rw [this, analyticOrderNatAt, analyticOrderAt_centeredMonomial]
        simp
      have h2 : analyticOrderNatAt P₀ 0 = 0 := by
        rw [analyticOrderNatAt, analyticOrderAt_eq_zero (f := P₀) (z₀ := 0) |>.mpr
          (Or.inr (by rw [hP₀0]; exact one_ne_zero))]
        rfl
      rw [h1, h2, hm]; ring
    · have h1 : analyticOrderNatAt (fun w : ℂ ↦ w ^ (2 * m)) z = 0 := by
        rw [analyticOrderNatAt, analyticOrderAt_eq_zero (f := fun w : ℂ ↦ w ^ (2 * m)) (z₀ := z)
          |>.mpr (Or.inr (pow_ne_zero _ hz))]
        rfl
      rw [h1, zero_add, hP₀_def, analyticOrderNatAt_evenProduct hτ2 hz,
        ← Set.ncard_eq_toFinset_card _ _, ncard_factor_eq_analyticOrderNatAt heven he hz]
  -- the zero-free quotient and its logarithm
  obtain ⟨g, hg, hgne, hfg⟩ := exists_quotient hf hP hne hPne hord
  obtain ⟨H, hH, hgH⟩ := exists_exp_eq_of_ne_zero hg hgne
  -- growth of `f` with the exponent `p`
  have hfgrowth' : ∀ z, ‖f z‖ ≤ (A * Real.exp B) * Real.exp (B * ‖z‖ ^ p) := by
    intro z
    have hle : ‖z‖ ^ ρ ≤ 1 + ‖z‖ ^ p := by
      rcases le_or_gt ‖z‖ 1 with h | h
      · have := Real.rpow_le_one (norm_nonneg z) h hρ₀.le
        linarith [Real.rpow_nonneg (norm_nonneg z) p]
      · have := Real.rpow_le_rpow_of_exponent_le h.le hρp.le
        linarith
    calc ‖f z‖ ≤ A * Real.exp (B * ‖z‖ ^ ρ) := hgrowth z
      _ ≤ A * Real.exp (B * (1 + ‖z‖ ^ p)) := by
          gcongr
      _ = (A * Real.exp B) * Real.exp (B * ‖z‖ ^ p) := by
          rw [mul_add, mul_one, Real.exp_add]; ring
  have hA' : 1 ≤ A * Real.exp B := one_le_mul_of_one_le_of_one_le hA (Real.one_le_exp hB)
  -- growth of `P₀`
  set K : ℝ := (1 + 2 / p) * ∑' k, ‖τ k‖ ^ p with hK_def
  have hK : 0 ≤ K := by
    rw [hK_def]
    exact mul_nonneg (by positivity) (tsum_nonneg fun k ↦ Real.rpow_nonneg (norm_nonneg _) _)
  have hPgrowth : ∀ z, ‖P₀ z‖ ≤ Real.exp (K * ‖z‖ ^ p) := fun z ↦
    norm_evenProduct_le hτ2 hp0 hp2.le hτp z
  -- the mean estimate and linearity of `H`
  have hmean : ∀ R : ℝ, 1 ≤ R → circleAverage (fun z ↦ |(H z).re|) 0 R
      ≤ (2 * (B + K)) * R ^ p + (2 * Real.log (A * Real.exp B) + |(H 0).re|) := by
    intro R hR
    have := circleAverage_abs_re_le (m := m) hf hP₀ hP₀0 hH hgH (fun z ↦ hfg z) hA' hB hK hp0.le
      hfgrowth' hPgrowth hR
    linarith
  obtain ⟨a, b, hab⟩ := eq_linear_of_circleAverage_abs_re_le hH hp2 hmean
  -- evenness of `g`, hence `b = 0`
  have hPeven : ∀ z, P (-z) = P z := by
    intro z
    simp only [hP_def, (even_two_mul m).neg_pow, hP₀_def, evenProduct_neg]
  have hgsym : ∀ z, g (-z) = g z := by
    have hfreq : ∃ᶠ z in 𝓝[≠] (0 : ℂ), g (-z) = g z := by
      refine Filter.Eventually.frequently ?_
      filter_upwards [nhdsWithin_le_nhds hP₀near, self_mem_nhdsWithin] with z hz1 hz2
      have hPz : P z ≠ 0 := mul_ne_zero (pow_ne_zero _ hz2) hz1
      have e1 := hfg (-z)
      rw [heven, hPeven, hfg z] at e1
      exact (mul_right_cancel₀ hPz e1).symm
    have h1 : AnalyticOnNhd ℂ (fun z ↦ g (-z)) univ := fun z _ ↦
      (hg.comp differentiable_id.neg).analyticAt z
    have h2 : AnalyticOnNhd ℂ g univ := fun z _ ↦ hg.analyticAt z
    exact fun z ↦
      h1.eqOn_of_preconnected_of_frequently_eq h2 isPreconnected_univ (mem_univ 0) hfreq (mem_univ z)
  have hb : b = 0 := by
    by_contra hb
    set z₀ : ℂ := Real.pi * Complex.I / (2 * b) with hz₀
    have h := hgsym z₀
    rw [← hgH, ← hgH, hab, hab] at h
    have h' : Complex.exp (a + b * z₀) / Complex.exp (a + b * -z₀) = 1 := by
      rw [h, div_self (Complex.exp_ne_zero _)]
    rw [← Complex.exp_sub] at h'
    have e : a + b * z₀ - (a + b * -z₀) = Real.pi * Complex.I := by
      rw [hz₀]; field_simp; ring
    rw [e, Complex.exp_pi_mul_I] at h'
    norm_num at h'
  -- assemble
  refine ⟨EvenHadamardData.ofHasProd (Complex.exp a) m τ P₀ (hasProd_evenProduct hτ2) fun z ↦ ?_⟩
  rw [hfg z, ← hgH z, hab z, hb, zero_mul, add_zero]
  simp only [hP_def]
  ring

end DBN

end -- Solutions.DBNPort.DBNHadamard

section -- Solutions.DBNPort.DBNM1Approx
/-
Provenance: ported from DrMurphyIsIn/qrh-debruijn-newman
(https://github.com/DrMurphyIsIn/qrh-debruijn-newman),
commit b96cb435c739ef83a541b92e5f9cb53793bb0db7, file lean/dbn/DBNM1Approx.lean,
which copies it byte-identically from DrMurphyIsIn/Arda (https://github.com/DrMurphyIsIn/Arda),
commit 9d224adfad0b78708dbcc4ab67d451e4b4bda859, file telperion/examples/dbn/lean/DBNM1Approx.lean.
Author: Peter W. Murphy.
Licensed under the Apache License, Version 2.0 (https://www.apache.org/licenses/LICENSE-2.0);
see LICENSE and NOTICE in this repository.

Modified in this repository (Apache-2.0, section 4(b)): import paths renamed; build options added;
the proof of `m1W_conj` repaired for a newer Mathlib; unused `m1W_zero_base` and `m1W_eq_iterate`
removed.
No statement of a kept declaration was changed. The original header below is kept verbatim; it may
mention declarations or files that this port does not include.
-/
/-
  DBNM1Approx -- lane m1, Route C milestone M1 (telperion/docs/ROUTE_C_SYNTHESIS_2026-09-23.md
  sections 5.2 and 7.2): the de Bruijn approximants REWEIGHTED at an arbitrary base time `t0`.

    m1W t0 δ N z := ∫_0^∞ cosh(δu)^N e^{t0 u²} Φ(u) cos(zu) du,       m1G t0 s N := m1W t0 (√(2s/N)) N.

  For `t0 = 0` it agrees with `DBNHeatApprox.Gδ` (`m1W_zero_base`).  The base weight
  `e^{t0 u²}` is carried inside the integrand (`m1WIntegrand = cosh(δu)^N · HIntegrand t0`), so
  `m1W t0 δ 0 = H t0` by definition.

  What IS proved here (axiom-clean, see AxiomGuardDBN.lean), for EVERY real `t0` (negative
  included):
    * integrability of the integrand; the shift identity `m1W t0 δ (N+1) = T_δ (m1W t0 δ N)`
      (`m1W_succ`), `m1W t0 δ 0 = H t0` (`m1W_zero`), hence `m1W t0 δ N = T_δ^N (H t0)`;
    * `m1W t0 δ N` is entire, even and real (`m1_differentiable_W`, `m1W_neg`, `m1W_conj`), and
      `m1W t0 δ N 0 > 0` (`m1_W_zero_re_pos`, from `Φ_pos`), so it is not identically zero;
    * the order bound `‖m1W t0 δ N z‖ ≤ (ΦBoundConst/π) e^{t0²/π} exp((2/3)((9 + N|δ| + ‖z‖)/2)^{3/2})`
      (`m1_norm_W_le_exp_rpow_norm`): order `≤ 3/2 < 2` for every real `t0`.  The only new input
      over `DBNHeatApprox.norm_Gδ_le_exp_rpow` is `t0 u² ≤ (π/4) e^{4u} + t0²/π`
      (`m1_mul_sq_le_exp`), absorbed by the double-exponential decay of `Φ`;
    * every approximant carries even Hadamard data (`m1_evenHadamardData_W`, via
      `DBNHadamard.evenHadamardData_of_order_lt_two`);
    * for `s ≥ 0`, `m1G t0 s N → H (t0 + s)` locally uniformly on `ℂ` (`m1_tendstoLocallyUniformly_G`).

  Nothing here is about the location of any zero; the parametric de Bruijn theorem is assembled in
  `DBNM1Parametric`.  Nothing here proves RH.  conjecture1_proved = False.
-/

set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000

open Real MeasureTheory Set Filter Topology ComplexConjugate

namespace DBN

/-! ### The reweighted approximants -/

/-- The integrand `cosh(δu)^N · e^{t0 u²} Φ(u) cos(zu)` of the reweighted approximant: the heat
integrand `HIntegrand t0` times the kernel weight `cosh(δu)^N`. -/
noncomputable def m1WIntegrand (t0 δ : ℝ) (N : ℕ) (z : ℂ) (u : ℝ) : ℂ :=
  ((Real.cosh (δ * u) ^ N : ℝ) : ℂ) * HIntegrand t0 z u

/-- The reweighted approximant `m1W t0 δ N z = ∫_0^∞ cosh(δu)^N e^{t0 u²} Φ(u) cos(zu) du`. -/
noncomputable def m1W (t0 δ : ℝ) (N : ℕ) (z : ℂ) : ℂ := ∫ u in Ioi (0 : ℝ), m1WIntegrand t0 δ N z u

/-- The reweighted de Bruijn approximant for the time increment `s`:
`m1G t0 s N = m1W t0 (√(2s/N)) N`, whose kernel `cosh(u √(2s/N))^N e^{t0 u²}` tends to
`e^{(t0 + s) u²}`. -/
noncomputable def m1G (t0 s : ℝ) (N : ℕ) : ℂ → ℂ := m1W t0 (Real.sqrt (2 * s / N)) N

@[fun_prop]
lemma m1_continuous_WIntegrand (t0 δ : ℝ) (N : ℕ) (z : ℂ) :
    Continuous (m1WIntegrand t0 δ N z) := by
  unfold m1WIntegrand
  fun_prop

/-- Pointwise bound for the heat integrand at an arbitrary real time. -/
lemma m1_norm_HIntegrand_le (t0 : ℝ) (z : ℂ) {u : ℝ} (hu : 0 ≤ u) :
    ‖HIntegrand t0 z u‖ ≤ Real.exp (t0 * u ^ 2) * |Φ u| * Real.exp (|z.im| * u) := by
  unfold HIntegrand
  rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
    Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  exact mul_le_mul_of_nonneg_left (norm_cos_mul_le hu z) (by positivity)

lemma m1_norm_WIntegrand (t0 δ : ℝ) (N : ℕ) (z : ℂ) (u : ℝ) :
    ‖m1WIntegrand t0 δ N z u‖ = Real.cosh (δ * u) ^ N * ‖HIntegrand t0 z u‖ := by
  unfold m1WIntegrand
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (pow_nonneg (Real.cosh_pos _).le N)]

/-- **The reweighted integrand is integrable on `(0, ∞)`** for every `t0`, `δ`, `N`, `z`. -/
theorem m1_integrableOn_WIntegrand (t0 δ : ℝ) (N : ℕ) (z : ℂ) :
    IntegrableOn (m1WIntegrand t0 δ N z) (Ioi 0) := by
  refine (integrableOn_exp_mul_abs_Φ (N * δ ^ 2 / 2 + t0) |z.im|).mono'
    (m1_continuous_WIntegrand t0 δ N z).aestronglyMeasurable ?_
  rw [ae_restrict_iff' measurableSet_Ioi]
  refine Eventually.of_forall fun u hu ↦ ?_
  have hu0 : 0 ≤ u := le_of_lt hu
  rw [m1_norm_WIntegrand]
  have h1 := m1_norm_HIntegrand_le t0 z hu0
  have h2 := cosh_pow_le_exp δ u N
  calc Real.cosh (δ * u) ^ N * ‖HIntegrand t0 z u‖
      ≤ Real.exp (N * δ ^ 2 / 2 * u ^ 2)
          * (Real.exp (t0 * u ^ 2) * |Φ u| * Real.exp (|z.im| * u)) :=
        mul_le_mul h2 h1 (norm_nonneg _) (Real.exp_pos _).le
    _ = Real.exp ((N * δ ^ 2 / 2 + t0) * u ^ 2 + |z.im| * u) * |Φ u| := by
        rw [add_mul, Real.exp_add, Real.exp_add]; ring

/-! ### The shift identity and the iterate -/

/-- Pointwise shift identity for the reweighted integrand. -/
lemma m1_WIntegrand_succ (t0 δ : ℝ) (N : ℕ) (z : ℂ) (u : ℝ) :
    m1WIntegrand t0 δ (N + 1) z u
      = (m1WIntegrand t0 δ N (z + Complex.I * δ) u
          + m1WIntegrand t0 δ N (z - Complex.I * δ) u) / 2 := by
  have hcos : Complex.cos ((z + Complex.I * δ) * u) + Complex.cos ((z - Complex.I * δ) * u)
      = 2 * Complex.cos (z * u) * ((Real.cosh (δ * u) : ℝ) : ℂ) := by
    rw [Complex.cos_add_cos, Complex.ofReal_cosh]
    have e1 : ((z + Complex.I * δ) * u + (z - Complex.I * δ) * u) / 2 = z * u := by ring
    have e2 : ((z + Complex.I * δ) * u - (z - Complex.I * δ) * u) / 2
        = ((δ * u : ℝ) : ℂ) * Complex.I := by push_cast; ring
    rw [e1, e2, Complex.cos_mul_I]
  unfold m1WIntegrand HIntegrand
  simp only [Complex.ofReal_pow]
  linear_combination (-(((Real.cosh (δ * u) : ℝ) : ℂ) ^ N * ((Real.exp (t0 * u ^ 2) : ℝ) : ℂ)
    * ((Φ u : ℝ) : ℂ) / 2)) * hcos

/-- **The shift identity**: `m1W t0 δ (N+1) = T_δ (m1W t0 δ N)`. -/
theorem m1W_succ (t0 δ : ℝ) (N : ℕ) : m1W t0 δ (N + 1) = shiftAvg δ (m1W t0 δ N) := by
  funext z
  unfold m1W shiftAvg
  simp_rw [m1_WIntegrand_succ]
  rw [integral_div, integral_add (m1_integrableOn_WIntegrand _ _ _ _)
    (m1_integrableOn_WIntegrand _ _ _ _)]

/-- `m1W t0 δ 0 = H t0` (no kernel weight). -/
theorem m1W_zero (t0 δ : ℝ) : m1W t0 δ 0 = H t0 := by
  funext z
  unfold m1W H m1WIntegrand
  simp


/-- **`m1W t0 δ N` is entire.** -/
theorem m1_differentiable_W (t0 δ : ℝ) (N : ℕ) : Differentiable ℂ (m1W t0 δ N) := by
  induction N with
  | zero => rw [m1W_zero]; exact differentiable_H t0
  | succ N ih => rw [m1W_succ]; exact differentiable_shiftAvg ih δ

/-- **`m1W t0 δ N` is even.** -/
theorem m1W_neg (t0 δ : ℝ) (N : ℕ) (z : ℂ) : m1W t0 δ N (-z) = m1W t0 δ N z := by
  unfold m1W m1WIntegrand HIntegrand
  simp only [neg_mul, Complex.cos_neg]

/-- **`m1W t0 δ N` is real**: `m1W t0 δ N (conj z) = conj (m1W t0 δ N z)`. -/
theorem m1W_conj (t0 δ : ℝ) (N : ℕ) (z : ℂ) : m1W t0 δ N (conj z) = conj (m1W t0 δ N z) := by
  unfold m1W
  rw [← integral_conj]
  refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi (fun u _ => ?_)
  unfold m1WIntegrand HIntegrand
  simp only [map_mul, Complex.conj_ofReal, ← Complex.cos_conj]

/-! ### Positivity at the origin -/

/-- **`m1W t0 δ N 0 > 0`**, so every reweighted approximant is not identically zero. -/
theorem m1_W_zero_re_pos (t0 δ : ℝ) (N : ℕ) : 0 < (m1W t0 δ N 0).re := by
  have hfun : (fun u ↦ m1WIntegrand t0 δ N 0 u)
      = fun u ↦ ((Real.cosh (δ * u) ^ N * Real.exp (t0 * u ^ 2) * Φ u : ℝ) : ℂ) := by
    funext u
    unfold m1WIntegrand HIntegrand
    simp only [zero_mul, Complex.cos_zero, mul_one]
    push_cast
    ring
  have h0 : m1W t0 δ N 0
      = ((∫ u in Ioi (0 : ℝ), Real.cosh (δ * u) ^ N * Real.exp (t0 * u ^ 2) * Φ u : ℝ) : ℂ) := by
    unfold m1W
    rw [hfun]
    exact integral_ofReal
  rw [h0, Complex.ofReal_re]
  refine setIntegral_weight_mul_Φ_pos (w := fun u ↦ Real.cosh (δ * u) ^ N * Real.exp (t0 * u ^ 2))
    (fun u ↦ mul_pos (pow_pos (Real.cosh_pos _) N) (Real.exp_pos _)) ?_
  refine (integrableOn_exp_mul_abs_Φ (N * δ ^ 2 / 2 + t0) 0).mono'
    (by fun_prop : Continuous (fun u : ℝ ↦
      Real.cosh (δ * u) ^ N * Real.exp (t0 * u ^ 2) * Φ u)).aestronglyMeasurable ?_
  refine Eventually.of_forall fun u ↦ ?_
  have h2 := cosh_pow_le_exp δ u N
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (pow_nonneg (Real.cosh_pos _).le N),
    abs_of_pos (Real.exp_pos _)]
  calc Real.cosh (δ * u) ^ N * Real.exp (t0 * u ^ 2) * |Φ u|
      ≤ Real.exp (N * δ ^ 2 / 2 * u ^ 2) * Real.exp (t0 * u ^ 2) * |Φ u| := by gcongr
    _ = Real.exp ((N * δ ^ 2 / 2 + t0) * u ^ 2 + 0 * u) * |Φ u| := by
        rw [zero_mul, add_zero, add_mul, Real.exp_add]

theorem m1_W_zero_ne_zero (t0 δ : ℝ) (N : ℕ) : m1W t0 δ N 0 ≠ 0 := by
  intro h
  have := m1_W_zero_re_pos t0 δ N
  rw [h, Complex.zero_re] at this
  exact lt_irrefl _ this

/-! ### Order bound `≤ 3/2`, uniform in the sign of `t0` -/

/-- `t0 u² ≤ (π/4) e^{4u} + t0²/π` for `u ≥ 0` and EVERY real `t0`
(`u² ≤ e^{2u}` and `|t0| x ≤ (π/4) x² + t0²/π`). -/
lemma m1_mul_sq_le_exp (t0 : ℝ) {u : ℝ} (hu : 0 ≤ u) :
    t0 * u ^ 2 ≤ π / 4 * Real.exp (4 * u) + t0 ^ 2 / π := by
  have hπ := Real.pi_pos
  have h1 : u ≤ Real.exp u := by linarith [Real.add_one_le_exp u]
  have h2 : u ^ 2 ≤ Real.exp (2 * u) := by
    rw [show 2 * u = u + u by ring, Real.exp_add, sq]
    exact mul_le_mul h1 h1 hu (Real.exp_pos _).le
  have h3 : t0 * u ^ 2 ≤ |t0| * Real.exp (2 * u) :=
    calc t0 * u ^ 2 ≤ |t0| * u ^ 2 := mul_le_mul_of_nonneg_right (le_abs_self t0) (sq_nonneg u)
      _ ≤ |t0| * Real.exp (2 * u) := mul_le_mul_of_nonneg_left h2 (abs_nonneg t0)
  have h4 : Real.exp (4 * u) = Real.exp (2 * u) ^ 2 := by
    rw [sq, ← Real.exp_add]; congr 1; ring
  rw [h4]
  set x : ℝ := Real.exp (2 * u)
  have h5 : |t0| * x ≤ π / 4 * x ^ 2 + t0 ^ 2 / π := by
    rw [← sq_abs t0]
    have key : π / 4 * x ^ 2 + |t0| ^ 2 / π - |t0| * x = (π * x - 2 * |t0|) ^ 2 / (4 * π) := by
      field_simp
      ring
    have : 0 ≤ (π * x - 2 * |t0|) ^ 2 / (4 * π) := by positivity
    linarith
  linarith

/-- `(8/3) u³ + π u ≤ (π/4) e^{4u}` for `u ≥ 0` (four terms of the exponential series). -/
lemma m1_cube_add_le_exp {u : ℝ} (hu : 0 ≤ u) :
    8 / 3 * u ^ 3 + π * u ≤ π / 4 * Real.exp (4 * u) := by
  have h := Real.sum_le_exp_of_nonneg (by positivity : (0 : ℝ) ≤ 4 * u) 4
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at h
  norm_num at h
  have hπ : 3 < π := Real.pi_gt_three
  have hu3 : 0 ≤ u ^ 3 := by positivity
  have hu2 : 0 ≤ u ^ 2 := by positivity
  nlinarith [mul_nonneg (le_of_lt Real.pi_pos) hu3, mul_nonneg (le_of_lt Real.pi_pos) hu2,
    mul_nonneg (le_of_lt Real.pi_pos) hu]

/-- Pointwise majorant of the reweighted integrand with integrable, `z`-free decay:
`‖m1WIntegrand t0 δ N z u‖ ≤ ΦBoundConst e^{t0²/π} exp((2/3)(A/2)^{3/2}) e^{−πu}`,
`A = 9 + N|δ| + |Im z|`, for `u ≥ 0`. -/
lemma m1_norm_WIntegrand_le_rpow (t0 δ : ℝ) (N : ℕ) (z : ℂ) {u : ℝ} (hu : 0 ≤ u) :
    ‖m1WIntegrand t0 δ N z u‖ ≤ ΦBoundConst * Real.exp (t0 ^ 2 / π)
      * Real.exp (2 / 3 * ((9 + N * |δ| + |z.im|) / 2) ^ (3 / 2 : ℝ)) * Real.exp (-π * u) := by
  set A : ℝ := 9 + N * |δ| + |z.im| with hA_def
  have hA : 0 ≤ A := by positivity
  have hΦ := abs_Φ_le hu
  have hC := ΦBoundConst_nonneg
  have hch : Real.cosh (δ * u) ^ N ≤ Real.exp (N * |δ| * u) := by
    calc Real.cosh (δ * u) ^ N ≤ Real.exp |δ * u| ^ N :=
          pow_le_pow_left₀ (Real.cosh_pos _).le (cosh_le_exp_abs _) N
      _ = Real.exp (N * |δ| * u) := by
          rw [← Real.exp_nat_mul, abs_mul, abs_of_nonneg hu]; ring_nf
  have hkey : A * u + t0 * u ^ 2 - π / 2 * Real.exp (4 * u)
      ≤ 2 / 3 * (A / 2) ^ (3 / 2 : ℝ) + t0 ^ 2 / π + -π * u := by
    have h1 := mul_le_rpow_add_cube hA hu
    have h2 := m1_cube_add_le_exp hu
    have h3 := m1_mul_sq_le_exp t0 hu
    linarith
  rw [m1_norm_WIntegrand]
  have hH := m1_norm_HIntegrand_le t0 z hu
  have hHΦ : ‖HIntegrand t0 z u‖ ≤ Real.exp (t0 * u ^ 2)
      * (ΦBoundConst * (Real.exp (9 * u) * Real.exp (-(π / 2) * Real.exp (4 * u))))
      * Real.exp (|z.im| * u) := by
    refine hH.trans ?_
    gcongr
  calc Real.cosh (δ * u) ^ N * ‖HIntegrand t0 z u‖
      ≤ Real.exp (N * |δ| * u) * (Real.exp (t0 * u ^ 2)
          * (ΦBoundConst * (Real.exp (9 * u) * Real.exp (-(π / 2) * Real.exp (4 * u))))
          * Real.exp (|z.im| * u)) :=
        mul_le_mul hch hHΦ (norm_nonneg _) (Real.exp_pos _).le
    _ = ΦBoundConst * Real.exp (A * u + t0 * u ^ 2 - π / 2 * Real.exp (4 * u)) := by
        have e : Real.exp (A * u + t0 * u ^ 2 - π / 2 * Real.exp (4 * u))
            = Real.exp (N * |δ| * u) * Real.exp (t0 * u ^ 2) * Real.exp (9 * u)
              * Real.exp (-(π / 2) * Real.exp (4 * u)) * Real.exp (|z.im| * u) := by
          rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add, hA_def]
          ring_nf
        rw [e]
        ring
    _ ≤ ΦBoundConst * Real.exp (2 / 3 * (A / 2) ^ (3 / 2 : ℝ) + t0 ^ 2 / π + -π * u) := by
        gcongr
    _ = ΦBoundConst * Real.exp (t0 ^ 2 / π) * Real.exp (2 / 3 * (A / 2) ^ (3 / 2 : ℝ))
          * Real.exp (-π * u) := by
        rw [Real.exp_add, Real.exp_add]; ring

/-- **Order bound `≤ 3/2` for every real `t0`.**  With `A = 9 + N|δ| + |Im z|`,
`‖m1W t0 δ N z‖ ≤ (ΦBoundConst/π) e^{t0²/π} exp((2/3)(A/2)^{3/2})`. -/
theorem m1_norm_W_le_exp_rpow (t0 δ : ℝ) (N : ℕ) (z : ℂ) :
    ‖m1W t0 δ N z‖ ≤ ΦBoundConst / π * Real.exp (t0 ^ 2 / π)
      * Real.exp (2 / 3 * ((9 + N * |δ| + |z.im|) / 2) ^ (3 / 2 : ℝ)) := by
  set E : ℝ := Real.exp (2 / 3 * ((9 + N * |δ| + |z.im|) / 2) ^ (3 / 2 : ℝ)) with hE
  have hint : IntegrableOn
      (fun u : ℝ ↦ ΦBoundConst * Real.exp (t0 ^ 2 / π) * E * Real.exp (-π * u)) (Ioi 0) :=
    (exp_neg_integrableOn_Ioi 0 Real.pi_pos).const_mul _
  unfold m1W
  refine (norm_integral_le_of_norm_le hint ?_).trans (le_of_eq ?_)
  · rw [ae_restrict_iff' measurableSet_Ioi]
    exact Eventually.of_forall fun u hu ↦ m1_norm_WIntegrand_le_rpow t0 δ N z (le_of_lt hu)
  · rw [integral_const_mul, integral_exp_mul_Ioi (by linarith [Real.pi_pos]) 0]
    simp only [mul_zero, Real.exp_zero]
    field_simp

/-- **Order bound `≤ 3/2`, in `‖z‖`.** -/
theorem m1_norm_W_le_exp_rpow_norm (t0 δ : ℝ) (N : ℕ) (z : ℂ) :
    ‖m1W t0 δ N z‖ ≤ ΦBoundConst / π * Real.exp (t0 ^ 2 / π)
      * Real.exp (2 / 3 * ((9 + N * |δ| + ‖z‖) / 2) ^ (3 / 2 : ℝ)) := by
  refine (m1_norm_W_le_exp_rpow t0 δ N z).trans ?_
  have hC : 0 ≤ ΦBoundConst / π * Real.exp (t0 ^ 2 / π) :=
    mul_nonneg (div_nonneg ΦBoundConst_nonneg Real.pi_pos.le) (Real.exp_pos _).le
  gcongr
  exact Complex.abs_im_le_norm z

/-- **Order `3/2` growth bound in the shape the factorisation theorem consumes.** -/
lemma m1_norm_W_le_growth (t0 δ : ℝ) (N : ℕ) :
    ∃ A B : ℝ, 1 ≤ A ∧ 0 ≤ B ∧
      ∀ z, ‖m1W t0 δ N z‖ ≤ A * Real.exp (B * ‖z‖ ^ (3 / 2 : ℝ)) := by
  obtain ⟨c₀, hc₀⟩ : ∃ c : ℝ, c = 9 + N * |δ| := ⟨_, rfl⟩
  have hc₀0 : 0 ≤ c₀ := by rw [hc₀]; positivity
  have hC : 0 ≤ ΦBoundConst / π * Real.exp (t0 ^ 2 / π) :=
    mul_nonneg (div_nonneg ΦBoundConst_nonneg Real.pi_pos.le) (Real.exp_pos _).le
  refine ⟨max 1 (ΦBoundConst / π * Real.exp (t0 ^ 2 / π) * Real.exp (2 / 3 * c₀ ^ (3 / 2 : ℝ))),
    2 / 3, le_max_left _ _, by norm_num, fun z ↦ ?_⟩
  have h := m1_norm_W_le_exp_rpow_norm t0 δ N z
  rw [← hc₀] at h
  have hz0 : 0 ≤ ‖z‖ := norm_nonneg z
  have hmax : ((c₀ + ‖z‖) / 2) ^ (3 / 2 : ℝ) ≤ c₀ ^ (3 / 2 : ℝ) + ‖z‖ ^ (3 / 2 : ℝ) := by
    rcases le_total c₀ ‖z‖ with hle | hle
    · calc ((c₀ + ‖z‖) / 2) ^ (3 / 2 : ℝ) ≤ ‖z‖ ^ (3 / 2 : ℝ) :=
            Real.rpow_le_rpow (by linarith) (by linarith) (by norm_num)
        _ ≤ c₀ ^ (3 / 2 : ℝ) + ‖z‖ ^ (3 / 2 : ℝ) :=
            le_add_of_nonneg_left (Real.rpow_nonneg hc₀0 _)
    · calc ((c₀ + ‖z‖) / 2) ^ (3 / 2 : ℝ) ≤ c₀ ^ (3 / 2 : ℝ) :=
            Real.rpow_le_rpow (by linarith) (by linarith) (by norm_num)
        _ ≤ c₀ ^ (3 / 2 : ℝ) + ‖z‖ ^ (3 / 2 : ℝ) :=
            le_add_of_nonneg_right (Real.rpow_nonneg hz0 _)
  calc ‖m1W t0 δ N z‖
      ≤ ΦBoundConst / π * Real.exp (t0 ^ 2 / π)
          * Real.exp (2 / 3 * ((c₀ + ‖z‖) / 2) ^ (3 / 2 : ℝ)) := h
    _ ≤ ΦBoundConst / π * Real.exp (t0 ^ 2 / π)
          * Real.exp (2 / 3 * (c₀ ^ (3 / 2 : ℝ) + ‖z‖ ^ (3 / 2 : ℝ))) := by
        gcongr
    _ = (ΦBoundConst / π * Real.exp (t0 ^ 2 / π) * Real.exp (2 / 3 * c₀ ^ (3 / 2 : ℝ)))
          * Real.exp (2 / 3 * ‖z‖ ^ (3 / 2 : ℝ)) := by
        rw [mul_add, Real.exp_add]; ring
    _ ≤ max 1 (ΦBoundConst / π * Real.exp (t0 ^ 2 / π) * Real.exp (2 / 3 * c₀ ^ (3 / 2 : ℝ)))
          * Real.exp (2 / 3 * ‖z‖ ^ (3 / 2 : ℝ)) := by
        gcongr
        exact le_max_right _ _

/-- **Every reweighted approximant carries even Hadamard data** (for every real `t0`, `δ`, `N`). -/
theorem m1_evenHadamardData_W (t0 δ : ℝ) (N : ℕ) : Nonempty (EvenHadamardData (m1W t0 δ N)) := by
  obtain ⟨A, B, hA, hB, hgrowth⟩ := m1_norm_W_le_growth t0 δ N
  exact evenHadamardData_of_order_lt_two (m1_differentiable_W t0 δ N) (m1W_neg t0 δ N)
    ⟨0, m1_W_zero_ne_zero t0 δ N⟩ hA hB (by norm_num) (by norm_num) hgrowth

/-! ### Convergence `m1G t0 s N → H (t0 + s)` -/

/-- The kernel-error integrand `(e^{su²} − cosh(√(2s/N) u)^N) e^{t0 u²} |Φ(u)| e^{Ru}`. -/
noncomputable def m1ErrIntegrand (t0 s R : ℝ) (N : ℕ) (u : ℝ) : ℝ :=
  (Real.exp (s * u ^ 2) - Real.cosh (Real.sqrt (2 * s / N) * u) ^ N)
    * (Real.exp (t0 * u ^ 2) * |Φ u| * Real.exp (R * u))

/-- The kernel error `∫_0^∞ (e^{su²} − cosh(√(2s/N) u)^N) e^{t0 u²} |Φ(u)| e^{Ru} du`, which
dominates `‖H (t0 + s) z − m1G t0 s N z‖` on the strip `|Im z| ≤ R`. -/
noncomputable def m1Err (t0 s R : ℝ) (N : ℕ) : ℝ := ∫ u in Ioi (0 : ℝ), m1ErrIntegrand t0 s R N u

lemma m1_continuous_ErrIntegrand (t0 s R : ℝ) (N : ℕ) : Continuous (m1ErrIntegrand t0 s R N) := by
  unfold m1ErrIntegrand
  fun_prop

lemma m1_ErrIntegrand_nonneg (t0 : ℝ) {s : ℝ} (hs : 0 ≤ s) (R : ℝ) (N : ℕ) (u : ℝ) :
    0 ≤ m1ErrIntegrand t0 s R N u := by
  unfold m1ErrIntegrand
  have := cosh_sqrt_pow_le hs N u
  have h : 0 ≤ Real.exp (s * u ^ 2) - Real.cosh (Real.sqrt (2 * s / N) * u) ^ N := by linarith
  positivity

lemma m1_ErrIntegrand_le (t0 s R : ℝ) (N : ℕ) (u : ℝ) :
    m1ErrIntegrand t0 s R N u ≤ Real.exp ((t0 + s) * u ^ 2 + R * u) * |Φ u| := by
  unfold m1ErrIntegrand
  have h0 : 0 ≤ Real.cosh (Real.sqrt (2 * s / N) * u) ^ N := pow_nonneg (Real.cosh_pos _).le N
  have h1 : Real.exp (s * u ^ 2) - Real.cosh (Real.sqrt (2 * s / N) * u) ^ N
      ≤ Real.exp (s * u ^ 2) := by linarith
  calc (Real.exp (s * u ^ 2) - Real.cosh (Real.sqrt (2 * s / N) * u) ^ N)
        * (Real.exp (t0 * u ^ 2) * |Φ u| * Real.exp (R * u))
      ≤ Real.exp (s * u ^ 2) * (Real.exp (t0 * u ^ 2) * |Φ u| * Real.exp (R * u)) :=
        mul_le_mul_of_nonneg_right h1 (by positivity)
    _ = Real.exp ((t0 + s) * u ^ 2 + R * u) * |Φ u| := by
        rw [add_mul, Real.exp_add, Real.exp_add]; ring

lemma m1_integrableOn_ErrIntegrand (t0 : ℝ) {s : ℝ} (hs : 0 ≤ s) (R : ℝ) (N : ℕ) :
    IntegrableOn (m1ErrIntegrand t0 s R N) (Ioi 0) := by
  refine (integrableOn_exp_mul_abs_Φ (t0 + s) R).mono'
    (m1_continuous_ErrIntegrand t0 s R N).aestronglyMeasurable ?_
  refine Eventually.of_forall fun u ↦ ?_
  rw [Real.norm_eq_abs, abs_of_nonneg (m1_ErrIntegrand_nonneg t0 hs R N u)]
  exact m1_ErrIntegrand_le t0 s R N u

/-- **The reweighted kernel error tends to `0`** (dominated convergence, majorant
`e^{(t0+s)u² + Ru} |Φ(u)|`). -/
theorem m1_tendsto_Err (t0 : ℝ) {s : ℝ} (hs : 0 ≤ s) (R : ℝ) :
    Tendsto (m1Err t0 s R) atTop (𝓝 0) := by
  have h := tendsto_integral_of_dominated_convergence (μ := volume.restrict (Ioi (0 : ℝ)))
    (F := fun N u ↦ m1ErrIntegrand t0 s R N u) (f := fun _ ↦ (0 : ℝ))
    (fun u ↦ Real.exp ((t0 + s) * u ^ 2 + R * u) * |Φ u|)
    (fun N ↦ (m1_continuous_ErrIntegrand t0 s R N).aestronglyMeasurable)
    (integrableOn_exp_mul_abs_Φ (t0 + s) R)
    (fun N ↦ Eventually.of_forall fun u ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (m1_ErrIntegrand_nonneg t0 hs R N u)]
      exact m1_ErrIntegrand_le t0 s R N u)
    (Eventually.of_forall fun u ↦ by
      have hk := tendsto_cosh_sqrt_pow hs u
      have := ((tendsto_const_nhds (x := Real.exp (s * u ^ 2))).sub hk).mul_const
        (Real.exp (t0 * u ^ 2) * |Φ u| * Real.exp (R * u))
      simpa [m1ErrIntegrand] using this)
  simp only [integral_zero] at h
  exact h

/-- The heat integrand at time `t0 + s` minus the reweighted integrand is the kernel difference
times the heat integrand at time `t0`. -/
lemma m1_HIntegrand_sub_WIntegrand (t0 s δ : ℝ) (N : ℕ) (z : ℂ) (u : ℝ) :
    HIntegrand (t0 + s) z u - m1WIntegrand t0 δ N z u
      = ((Real.exp (s * u ^ 2) - Real.cosh (δ * u) ^ N : ℝ) : ℂ) * HIntegrand t0 z u := by
  have he : Real.exp ((t0 + s) * u ^ 2) = Real.exp (s * u ^ 2) * Real.exp (t0 * u ^ 2) := by
    rw [← Real.exp_add]; congr 1; ring
  unfold m1WIntegrand HIntegrand
  rw [he]
  push_cast
  ring

/-- **Pointwise error bound on a strip**: for `s ≥ 0` and `|Im z| ≤ R`,
`‖H (t0 + s) z − m1G t0 s N z‖ ≤ m1Err t0 s R N`. -/
theorem m1_norm_H_sub_G_le (t0 : ℝ) {s : ℝ} (hs : 0 ≤ s) (N : ℕ) {z : ℂ} {R : ℝ}
    (hR : |z.im| ≤ R) : ‖H (t0 + s) z - m1G t0 s N z‖ ≤ m1Err t0 s R N := by
  unfold m1G m1W H m1Err
  rw [← integral_sub (integrableOn_HIntegrand (t0 + s) z) (m1_integrableOn_WIntegrand _ _ N z)]
  refine norm_integral_le_of_norm_le (m1_integrableOn_ErrIntegrand t0 hs R N) ?_
  rw [ae_restrict_iff' measurableSet_Ioi]
  refine Eventually.of_forall fun u hu ↦ ?_
  have hu0 : 0 ≤ u := le_of_lt hu
  have h2 : 0 ≤ Real.exp (s * u ^ 2) - Real.cosh (Real.sqrt (2 * s / N) * u) ^ N := by
    linarith [cosh_sqrt_pow_le hs N u]
  rw [m1_HIntegrand_sub_WIntegrand, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg h2]
  unfold m1ErrIntegrand
  refine mul_le_mul_of_nonneg_left ((m1_norm_HIntegrand_le t0 z hu0).trans ?_) h2
  gcongr

/-- **`m1G t0 s N → H (t0 + s)` uniformly on every horizontal strip `|Im z| ≤ R`** (`s ≥ 0`). -/
theorem m1_tendstoUniformlyOn_G (t0 : ℝ) {s : ℝ} (hs : 0 ≤ s) (R : ℝ) :
    TendstoUniformlyOn (m1G t0 s) (H (t0 + s)) atTop {z : ℂ | |z.im| ≤ R} := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  filter_upwards [(m1_tendsto_Err t0 hs R).eventually_lt_const hε] with N hN z hz
  rw [dist_eq_norm]
  exact lt_of_le_of_lt (m1_norm_H_sub_G_le t0 hs N hz) hN

/-- **`m1G t0 s N → H (t0 + s)` locally uniformly on `ℂ`** (`s ≥ 0`, every real `t0`). -/
theorem m1_tendstoLocallyUniformly_G (t0 : ℝ) {s : ℝ} (hs : 0 ≤ s) :
    TendstoLocallyUniformly (m1G t0 s) (H (t0 + s)) atTop := by
  intro u hu x
  refine ⟨{z : ℂ | |z.im| < |x.im| + 1}, ?_, ?_⟩
  · apply IsOpen.mem_nhds
    · exact isOpen_lt (continuous_abs.comp Complex.continuous_im) continuous_const
    · simp
  · filter_upwards [m1_tendstoUniformlyOn_G t0 hs (|x.im| + 1) u hu] with N hN z hz
    exact hN z (le_of_lt hz)

end DBN
end -- Solutions.DBNPort.DBNM1Approx

section -- Solutions.DBNPort.DBNM1Parametric
/-
Provenance: ported from DrMurphyIsIn/qrh-debruijn-newman
(https://github.com/DrMurphyIsIn/qrh-debruijn-newman),
commit b96cb435c739ef83a541b92e5f9cb53793bb0db7, file lean/dbn/DBNM1Parametric.lean,
which copies it byte-identically from DrMurphyIsIn/Arda (https://github.com/DrMurphyIsIn/Arda),
commit 9d224adfad0b78708dbcc4ab67d451e4b4bda859, file telperion/examples/dbn/lean/DBNM1Parametric.lean.
Author: Peter W. Murphy.
Licensed under the Apache License, Version 2.0 (https://www.apache.org/licenses/LICENSE-2.0);
see LICENSE and NOTICE in this repository.

Modified in this repository (Apache-2.0, section 4(b)): import path renamed; build options added;
five unused declarations removed (`m1_H_real_zeros_of_le`, `m1_im_sq_le_of_upper_zero_free`,
`m1_real_zeros_of_upper_zero_free`, `dbn_debruijn_parametric`, `dbn_real_zeros_upset`).
No statement of a kept declaration was changed. The original header below is kept verbatim; it may
mention declarations or files that this port does not include.
-/
/-
  DBNM1Parametric -- lane m1, Route C milestone M1a/M1b (telperion/docs/ROUTE_C_SYNTHESIS_2026-09-23.md
  sections 5.2 rank 1 and 7.2): de Bruijn's heat-flow contraction in PARAMETRIC form
  (de Bruijn, Duke Math. J. 17 (1950), Thm 13; Polymath15 arXiv:1904.12438, Thm 3.2), and the
  up-set property of the real-zero times.

    M1a  `dbn_debruijn_parametric`: for every real `t0` and `Y`, if every zero of `H_{t0}` has
         `(Im z)² ≤ Y`, then for every `t ≥ t0` every zero of `H_t` has
         `(Im z)² ≤ max (Y − 2(t − t0)) 0`.
    M1b  `dbn_real_zeros_upset`: if every zero of `H_{t0}` is real, so is every zero of `H_t` for
         every `t ≥ t0` (the `Y = 0` case).

  RANGE OF `t0`.  All real `t0`, negative included: the reweighted approximants of
  `DBNM1Approx` have order `≤ 3/2` for every real `t0` (`m1_norm_W_le_growth`; the base weight
  `e^{t0 u²}` is absorbed by the double-exponential decay of `Φ`), so no `0 ≤ t0` side condition
  is needed.

  Proof.  Fix `s = t − t0 > 0`, `N ≥ 1`, `δ = √(2s/N)`.  The approximants `F k = m1W t0 δ k`
  satisfy `F 0 = H t0`, `F (k+1) = T_δ (F k)`, are real, and carry even Hadamard data
  (`m1_evenHadamardData_W`); the iterated step lemma `zero_im_sq_le_of_shiftAvg_iterate`
  (DBNStep) puts the zeros of `F N = m1G t0 s N` in `(Im z)² ≤ max (Y − Nδ²) 0 = max (Y − 2s) 0`.
  Hurwitz (`hurwitz_ne_zero_of_entire`) transfers this to the locally uniform limit `H (t0 + s)`
  (`m1_tendstoLocallyUniformly_G`), which is not identically zero (`H_zero_ne_zero`).

  IMPORT CLOSURE.  {DBNDefs, DBNStep, DBNHurwitz, DBNHeatApprox, DBNHadamard*, DBNM1Approx,
  Mathlib, Lc.LiCriterion.Basic}.  No DBNStrip, no DBNXi, no registry theorem: the strip of `H_0`
  is not an input (it only instantiates the hypothesis at `t0 = 0`, `Y = 1`; see
  `DBNM1Controls`).

  SCOPE.  Both theorems are CONDITIONAL on information about `H_{t0}` supplied by the caller;
  neither says anything about where the zeros of `H_0` lie inside the strip, and the de
  Bruijn-Newman constant is not defined on this island.  `Λ ≤ 0` is RH; nothing here proves it.
  conjecture1_proved = False.
-/

set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000

open Set Filter Topology ComplexConjugate

namespace DBN

/-- **Zeros of the reweighted approximants**: if every zero of `H_{t0}` has `(Im z)² ≤ Y`, then
for `s > 0` and `N ≥ 1` every zero of `m1G t0 s N` has `(Im z)² ≤ max (Y − 2s) 0`. -/
theorem m1_G_zero_im_sq_le {t0 Y : ℝ} (h0 : ∀ z : ℂ, H t0 z = 0 → z.im ^ 2 ≤ Y) {s : ℝ}
    (hs : 0 < s) {N : ℕ} (hN : 1 ≤ N) {z : ℂ} (hz : m1G t0 s N z = 0) :
    z.im ^ 2 ≤ max (Y - 2 * s) 0 := by
  set δ : ℝ := Real.sqrt (2 * s / N) with hδ_def
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  have hδ : 0 < δ := Real.sqrt_pos.mpr (by positivity)
  have hδsq : (N : ℝ) * δ ^ 2 = 2 * s := by
    rw [hδ_def, Real.sq_sqrt (by positivity)]
    field_simp
  have hF0 : ∀ w : ℂ, m1W t0 δ 0 w = 0 → w.im ^ 2 ≤ Y := by
    intro w hw
    rw [m1W_zero] at hw
    exact h0 w hw
  have hiter := zero_im_sq_le_of_shiftAvg_iterate (F := m1W t0 δ) hδ (fun k ↦ m1W_succ t0 δ k)
    (fun k ↦ m1_evenHadamardData_W t0 δ k) (fun k w ↦ m1W_conj t0 δ k w) hF0 N z hz
  rwa [hδsq] at hiter

/-- **Parametric de Bruijn contraction, island form**: if every zero of `H_{t0}` has
`(Im z)² ≤ Y`, then for `s ≥ 0` every zero of `H (t0 + s)` has `(Im z)² ≤ max (Y − 2s) 0`.
Every real `t0` and `Y`. -/
theorem m1_H_zero_im_sq_le {t0 Y : ℝ} (h0 : ∀ z : ℂ, H t0 z = 0 → z.im ^ 2 ≤ Y) {s : ℝ}
    (hs : 0 ≤ s) {z : ℂ} (hz : H (t0 + s) z = 0) : z.im ^ 2 ≤ max (Y - 2 * s) 0 := by
  rcases eq_or_lt_of_le hs with hs0 | hspos
  · -- `s = 0`: the hypothesis itself
    subst hs0
    rw [add_zero] at hz
    rw [mul_zero, sub_zero]
    exact le_max_of_le_left (h0 z hz)
  · -- `s > 0`: step lemma on the approximants, then Hurwitz
    by_contra hlt
    have hlt' : max (Y - 2 * s) 0 < z.im ^ 2 := lt_of_not_ge hlt
    have hU : IsOpen {w : ℂ | max (Y - 2 * s) 0 < w.im ^ 2} :=
      isOpen_lt continuous_const (Complex.continuous_im.pow 2)
    refine hurwitz_ne_zero_of_entire hU (fun N ↦ m1_differentiable_W t0 _ N) ?_
      (differentiable_H (t0 + s)) (m1_tendstoLocallyUniformly_G t0 hs)
      ⟨0, H_zero_ne_zero (t0 + s)⟩ hlt' hz
    filter_upwards [eventually_ge_atTop 1] with N hN w hw hGw
    exact absurd (m1_G_zero_im_sq_le h0 hspos hN hGw) (not_le.mpr hw)

/-- The `t ≥ t0` form of `m1_H_zero_im_sq_le`. -/
theorem m1_H_zero_im_sq_le_of_le {t0 Y : ℝ} (h0 : ∀ z : ℂ, H t0 z = 0 → z.im ^ 2 ≤ Y) {t : ℝ}
    (ht : t0 ≤ t) {z : ℂ} (hz : H t z = 0) : z.im ^ 2 ≤ max (Y - 2 * (t - t0)) 0 :=
  m1_H_zero_im_sq_le h0 (sub_nonneg.mpr ht) (by rwa [add_sub_cancel])


/-- **Real zeros once the strip has closed**: if every zero of `H_{t0}` has `(Im z)² ≤ Y` and
`t0 ≤ t`, `Y ≤ 2 (t − t0)`, then every zero of `H_t` is real. -/
theorem m1_H_real_zeros_of_im_sq_le {t0 Y t : ℝ} (h0 : ∀ z : ℂ, H t0 z = 0 → z.im ^ 2 ≤ Y)
    (ht : t0 ≤ t) (hY : Y ≤ 2 * (t - t0)) {z : ℂ} (hz : H t z = 0) : z.im = 0 := by
  have h := m1_H_zero_im_sq_le_of_le h0 ht hz
  rw [max_eq_right (by linarith)] at h
  exact (pow_eq_zero_iff two_ne_zero).mp (le_antisymm h (sq_nonneg _))


end DBN

end -- Solutions.DBNPort.DBNM1Parametric

section -- Solutions.DBNPort.DBNXiRiemann
/-
Provenance: ported from DrMurphyIsIn/qrh-debruijn-newman
(https://github.com/DrMurphyIsIn/qrh-debruijn-newman),
commit b96cb435c739ef83a541b92e5f9cb53793bb0db7, file lean/dbn/DBNXiRiemann.lean,
which copies it byte-identically from DrMurphyIsIn/Arda (https://github.com/DrMurphyIsIn/Arda),
commit 9d224adfad0b78708dbcc4ab67d451e4b4bda859, file telperion/examples/dbn/lean/DBNXiRiemann.lean.
Author: Peter W. Murphy.
Licensed under the Apache License, Version 2.0 (https://www.apache.org/licenses/LICENSE-2.0);
see LICENSE and NOTICE in this repository.

Modified in this repository (Apache-2.0, section 4(b)): import path renamed; build options added;
six unused declarations removed (`summable_psi_term`, `thetaMoment_zero_eq_one_add_two_mul_pnat`,
`psi_nonneg`, `evenKernel_zero_eq_thetaMoment`, `psi_eq_evenKernel`, `continuousOn_psi`).
No statement of a kept declaration was changed. The original header below is kept verbatim; it may
mention declarations or files that this port does not include.
-/
/-
  DBNXiRiemann -- Route C / C2, module A of the design memo
  telperion/docs/DESIGN_RH_dbn_H0_eq_xi_2026-09-22.md (section 5, new work N1, N2, N5).

  Riemann's symmetric integral for Mathlib's ENTIRE completed zeta function:

    completedRiemannZeta₀ s = ∫_1^∞ ψ(x) (x^{s/2 - 1} + x^{(1-s)/2 - 1}) dx     for EVERY s ∈ ℂ,

  where ψ(x) = ∑_{n ≥ 1} exp(-π n² x) (`DBN.psi`).  No strip restriction: `Λ₀` is the Mellin
  transform of the modified theta kernel `f_modif`, which decays at both ends.

  What IS proved here (axiom-clean, see AxiomGuardDBN.lean):
    * N5: `θ(x) = 1 + 2 ψ(x)` for the `ℤ`-indexed theta sum, in both the Mathlib vocabulary
      (`evenKernel 0 x = 1 + 2 ψ(x)`) and the island's (`thetaMoment 0 u = 1 + 2 ψ(e^{4u})`),
      plus the bridge `evenKernel 0 (e^{4u}) = thetaMoment 0 u`;
    * N1 + N2 for an ARBITRARY weak FE-pair `P`: `P.Λ₀ w` is the sum of two `Ioi 1` integrals,
      the second one obtained from the `Ioo 0 1` piece of `f_modif` by the inversion `x ↦ 1/x`
      (done at the level of Mellin transforms: `mellin_comp_inv`, `mellin_cpow_smul`), together
      with the integrability of both `Ioi 1` integrands for every `w`;
    * the specialisation to `hurwitzEvenFEPair 0`, i.e. the displayed formula above.

  ROUTE (the memo flagged step (iv) as the shape risk).  The memo's primary route is kept for
  steps (i)-(iii): Mellin convergence of `f_modif` at every `w` from
  `(isStrongFEPair_toStrongFEPair P).hasMellin` (Mathlib's `mellinConvergent` is private), then
  `f_modif = A + B` split with `hasMellin_add`.  Step (iv) is NOT done by pushing the `Ioo 0 1`
  indicator through `integral_comp_rpow_Ioi` (p = -1) by hand.  Instead the pointwise identity
  `B x = ε x^{-k} A_g(1/x)` on `Ioi 0` (a three-case trichotomy using `P.h_feq`, where
  `A_g = (Ioi 1).indicator (g - g₀)`) turns the inversion into Mathlib's Mellin-level lemmas
  `mellin_const_smul`, `mellin_cpow_smul`, `mellin_comp_inv` (the last one is
  `integral_comp_rpow_Ioi` at p = -1, packaged).  No indicator is ever transported through a
  substitution, so the memo's fallback (substitute `x = e^v` on all of `Ioi 0`) was not needed.

  SCOPE.  This is a classical identity (Riemann 1859; Titchmarsh, The Theory of the Riemann
  Zeta-Function, 2nd ed., section 2.6; the memo cites section 10.1 for H_0) and one input to the
  representation theorem H_0 = ξ/8 (registry node RH.dbn_H0_eq_xi), which is NOT proved here and
  is itself not RH-equivalent.  Nothing here says anything about zeros of ζ, ξ or H_t.
  Nothing here proves RH.  conjecture1_proved = False.
-/

set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000

open Real MeasureTheory Set Filter Topology HurwitzZeta

namespace DBN

/-! ### `ψ(x) = ∑_{n ≥ 1} exp(-π n² x)` and the theta kernel (N5) -/

/-- Riemann's `ψ(x) = ∑_{n ≥ 1} exp(-π n² x)` (the positive half of the Jacobi theta sum). -/
noncomputable def psi (x : ℝ) : ℝ :=
  ∑' n : ℕ+, Real.exp (-Real.pi * (n : ℝ) ^ 2 * x)


/-- N5, series form: the `ℤ`-indexed theta sum is `1 + 2 ψ(x)` (the `n = 0` term is `1`). -/
lemma tsum_int_exp_eq_one_add_two_mul_psi {x : ℝ} (hx : 0 < x) :
    ∑' n : ℤ, Real.exp (-π * (n : ℝ) ^ 2 * x) = 1 + 2 * psi x := by
  rw [tsum_int_eq_zero_add_two_mul_tsum_pnat
    (f := fun n : ℤ ↦ Real.exp (-π * (n : ℝ) ^ 2 * x)) (fun n ↦ by simp)
    (by simpa using summable_thetaTerm 0 hx)]
  simp [psi]

/-- N5 in the island's variable: `thetaMoment 0 u = 1 + 2 ψ(e^{4u})` (the `k = 0` sibling of
`thetaMoment_eq_two_mul_pnat`). -/
lemma thetaMoment_zero_eq_one_add_two_mul_psi (u : ℝ) :
    thetaMoment 0 u = 1 + 2 * psi (Real.exp (4 * u)) := by
  unfold thetaMoment
  simpa using tsum_int_exp_eq_one_add_two_mul_psi (Real.exp_pos (4 * u))


/-- `ψ(e^{4u}) = (θ₀(u) - 1)/2` in the island's vocabulary. -/
lemma psi_exp_eq_thetaMoment (u : ℝ) : psi (Real.exp (4 * u)) = (thetaMoment 0 u - 1) / 2 := by
  rw [thetaMoment_zero_eq_one_add_two_mul_psi]
  ring


/-- Mathlib's even Hurwitz kernel at `a = 0` is the `ℤ`-indexed theta sum (for `x > 0`). -/
lemma evenKernel_zero_eq_tsum {x : ℝ} (hx : 0 < x) :
    evenKernel 0 x = ∑' n : ℤ, Real.exp (-π * (n : ℝ) ^ 2 * x) := by
  have h := (hasSum_int_evenKernel 0 hx).tsum_eq
  simp only [QuotientAddGroup.mk_zero, add_zero] at h
  exact h.symm

/-- `evenKernel 0 x = 1 + 2 ψ(x)` for `x > 0`. -/
lemma evenKernel_zero_eq_one_add_two_mul_psi {x : ℝ} (hx : 0 < x) :
    evenKernel 0 x = 1 + 2 * psi x := by
  rw [evenKernel_zero_eq_tsum hx, tsum_int_exp_eq_one_add_two_mul_psi hx]


/-! ### Riemann's two-`Ioi 1`-integral formula for an arbitrary weak FE-pair (N1, N2) -/

section FEPair

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- The modified kernel `f_modif` of any weak FE-pair is Mellin-convergent at EVERY `w`
(Mathlib's `IsStrongFEPair.mellinConvergent` is private; we go through `hasMellin`). -/
lemma weakFEPair_mellinConvergent_f_modif (P : WeakFEPair E) (w : ℂ) :
    MellinConvergent P.f_modif w :=
  (P.isStrongFEPair_toStrongFEPair.hasMellin w).1

/-- On `Ioi 1` the modified kernel is `f - f₀`. -/
lemma weakFEPair_f_modif_of_one_lt (P : WeakFEPair E) {x : ℝ} (hx : 1 < x) :
    P.f_modif x = P.f x - P.f₀ := by
  simp [WeakFEPair.f_modif, indicator_of_mem (mem_Ioi.mpr hx),
    indicator_of_notMem (notMem_Ioo_of_ge hx.le)]

/-- The `Ioi 1` integrand `x^{w-1} (f(x) - f₀)` is integrable for EVERY `w ∈ ℂ`. -/
theorem weakFEPair_integrableOn_Ioi_one (P : WeakFEPair E) (w : ℂ) :
    IntegrableOn (fun x : ℝ ↦ (x : ℂ) ^ (w - 1) • (P.f x - P.f₀)) (Ioi 1) := by
  have hconv : IntegrableOn (fun x : ℝ ↦ (x : ℂ) ^ (w - 1) • P.f_modif x) (Ioi 0) :=
    weakFEPair_mellinConvergent_f_modif P w
  refine (hconv.mono_set (Ioi_subset_Ioi zero_le_one)).congr_fun (fun x hx ↦ ?_)
    measurableSet_Ioi
  simp only [weakFEPair_f_modif_of_one_lt P hx]

/-- Mellin transform of a function supported on `Ioi 1`, as an `Ioi 1` integral (no
integrability needed). -/
lemma mellin_indicator_Ioi_one (F : ℝ → E) (v : ℂ) :
    mellin ((Ioi 1).indicator F) v = ∫ x in Ioi (1 : ℝ), (x : ℂ) ^ (v - 1) • F x := by
  have h : ∀ x : ℝ, (x : ℂ) ^ (v - 1) • (Ioi 1).indicator F x
      = (Ioi 1).indicator (fun x : ℝ ↦ (x : ℂ) ^ (v - 1) • F x) x :=
    fun x ↦ (indicator_smul_apply (Ioi 1) (fun x : ℝ ↦ (x : ℂ) ^ (v - 1)) F x).symm
  simp only [mellin, h]
  rw [setIntegral_indicator measurableSet_Ioi, inter_eq_right.mpr (Ioi_subset_Ioi zero_le_one)]

/-- **N1 + N2 for an arbitrary weak FE-pair.**  For every `w ∈ ℂ`,
`P.Λ₀ w = ∫_1^∞ x^{w-1} (f(x) - f₀) dx + ε ∫_1^∞ x^{k-w-1} (g(x) - g₀) dx`.
The second integral is the `Ioo 0 1` piece of `f_modif` after the inversion `x ↦ 1/x`, performed
on the Mellin transform (`mellin_comp_inv`) using the functional equation `P.h_feq`. -/
theorem weakFEPair_Λ₀_eq (P : WeakFEPair E) (w : ℂ) :
    P.Λ₀ w = (∫ x in Ioi (1 : ℝ), (x : ℂ) ^ (w - 1) • (P.f x - P.f₀))
      + P.ε • ∫ x in Ioi (1 : ℝ), (x : ℂ) ^ ((P.k : ℂ) - w - 1) • (P.g x - P.g₀) := by
  set A : ℝ → E := (Ioi 1).indicator (fun x ↦ P.f x - P.f₀) with hA
  set B : ℝ → E := (Ioo 0 1).indicator (fun x ↦ P.f x - (P.ε * ↑(x ^ (-P.k))) • P.g₀) with hB
  set Ag : ℝ → E := (Ioi 1).indicator (fun x ↦ P.g x - P.g₀) with hAg
  have hfm : P.f_modif = A + B := rfl
  have hconv := weakFEPair_mellinConvergent_f_modif P w
  -- the `Ioi 1` piece converges
  have hAconv : MellinConvergent A w := by
    have h1 : IntegrableOn ((Ioi (1 : ℝ)).indicator (fun x : ℝ ↦ (x : ℂ) ^ (w - 1) • P.f_modif x))
        (Ioi 0) := IntegrableOn.indicator hconv measurableSet_Ioi
    refine h1.congr_fun (fun x _ ↦ ?_) measurableSet_Ioi
    by_cases hx : x ∈ Ioi (1 : ℝ)
    · rw [indicator_of_mem hx, weakFEPair_f_modif_of_one_lt P hx, hA, indicator_of_mem hx]
    · rw [indicator_of_notMem hx, hA, indicator_of_notMem hx, smul_zero]
  -- hence so does the `Ioo 0 1` piece
  have hBconv : MellinConvergent B w := by
    have h1 : IntegrableOn (fun x : ℝ ↦ (x : ℂ) ^ (w - 1) • P.f_modif x
        - (x : ℂ) ^ (w - 1) • A x) (Ioi 0) := IntegrableOn.sub hconv hAconv
    refine h1.congr_fun (fun x _ ↦ ?_) measurableSet_Ioi
    simp only [hfm, Pi.add_apply, smul_add, add_sub_cancel_left]
  -- split the Mellin integral
  have hsplit : P.Λ₀ w = mellin A w + mellin B w := by
    show mellin P.f_modif w = _
    rw [hfm]
    exact (hasMellin_add hAconv hBconv).2
  -- the `Ioo 0 1` piece is the inverted `g`-piece
  have hBeq : ∀ x ∈ Ioi (0 : ℝ), B x = P.ε • ((x : ℂ) ^ (-(P.k : ℂ)) • Ag x⁻¹) := by
    intro x hx
    have hx0 : 0 < x := hx
    have hxk : ((x ^ (-P.k) : ℝ) : ℂ) = (x : ℂ) ^ (-(P.k : ℂ)) := by
      rw [Complex.ofReal_cpow hx0.le, Complex.ofReal_neg]
    rcases lt_trichotomy x 1 with hx1 | rfl | hx1
    · have hxi : 1 < x⁻¹ := (one_lt_inv₀ hx0).mpr hx1
      rw [hB, indicator_of_mem (mem_Ioo.mpr ⟨hx0, hx1⟩), hAg, indicator_of_mem (mem_Ioi.mpr hxi)]
      have hfe := P.h_feq x⁻¹ (inv_pos.mpr hx0)
      rw [one_div, inv_inv, Real.inv_rpow hx0.le, ← Real.rpow_neg hx0.le, hxk] at hfe
      rw [hfe, hxk, smul_sub, smul_sub, mul_smul, mul_smul]
    · simp [hB, hAg]
    · have hxi : x⁻¹ < 1 := inv_lt_one_of_one_lt₀ hx1
      rw [hB, indicator_of_notMem (notMem_Ioo_of_ge hx1.le), hAg,
        indicator_of_notMem (notMem_Ioi.mpr hxi.le), smul_zero, smul_zero]
  have hBmellin : mellin B w = P.ε • mellin Ag ((P.k : ℂ) - w) := by
    have h1 : mellin B w = mellin (fun x : ℝ ↦ P.ε • ((x : ℂ) ^ (-(P.k : ℂ)) • Ag x⁻¹)) w :=
      setIntegral_congr_fun measurableSet_Ioi (fun x hx ↦ by simp only [hBeq x hx])
    rw [h1, mellin_const_smul, mellin_cpow_smul (fun x : ℝ ↦ Ag x⁻¹) w (-(P.k : ℂ)),
      mellin_comp_inv]
    congr 2
    ring
  rw [hsplit, hBmellin, hA, hAg, mellin_indicator_Ioi_one, mellin_indicator_Ioi_one]

end FEPair

/-! ### Specialisation to the Riemann zeta function (`hurwitzEvenFEPair 0`) -/

/-- Pointwise, for `x > 0`: `x^{v-1} (θ(x) - 1) = 2 ψ(x) x^{v-1}`, where `θ = evenKernel 0` is
the kernel `f` of `hurwitzEvenFEPair 0` and `1` is its constant term `f₀`. -/
lemma hurwitzEvenFEPair_zero_integrand (v : ℂ) {x : ℝ} (hx : 0 < x) :
    (x : ℂ) ^ (v - 1) • ((hurwitzEvenFEPair 0).f x - (hurwitzEvenFEPair 0).f₀)
      = 2 * ((psi x : ℂ) * (x : ℂ) ^ (v - 1)) := by
  have hf : (hurwitzEvenFEPair 0).f x = (evenKernel 0 x : ℂ) := rfl
  have hf₀ : (hurwitzEvenFEPair 0).f₀ = 1 := by simp [hurwitzEvenFEPair]
  rw [hf, hf₀, evenKernel_zero_eq_one_add_two_mul_psi hx, smul_eq_mul]
  push_cast
  ring

/-- The integrand `ψ(x) x^{v-1}` is integrable on `(1, ∞)` for EVERY `v ∈ ℂ`. -/
theorem integrableOn_psi_mul_cpow (v : ℂ) :
    IntegrableOn (fun x : ℝ ↦ (psi x : ℂ) * (x : ℂ) ^ (v - 1)) (Ioi 1) := by
  have h : IntegrableOn (fun x : ℝ ↦ (1 / 2 : ℂ) * ((x : ℂ) ^ (v - 1) •
      ((hurwitzEvenFEPair 0).f x - (hurwitzEvenFEPair 0).f₀))) (Ioi 1) :=
    (weakFEPair_integrableOn_Ioi_one (hurwitzEvenFEPair 0) v).const_mul (1 / 2 : ℂ)
  refine IntegrableOn.congr_fun h (fun x hx ↦ ?_) measurableSet_Ioi
  rw [hurwitzEvenFEPair_zero_integrand v (zero_lt_one.trans hx)]
  ring

/-- `∫_1^∞ x^{v-1} (θ(x) - 1) dx = 2 ∫_1^∞ ψ(x) x^{v-1} dx` (no integrability needed). -/
lemma integral_hurwitzEvenFEPair_zero (v : ℂ) :
    ∫ x in Ioi (1 : ℝ), (x : ℂ) ^ (v - 1) • ((hurwitzEvenFEPair 0).f x - (hurwitzEvenFEPair 0).f₀)
      = 2 * ∫ x in Ioi (1 : ℝ), (psi x : ℂ) * (x : ℂ) ^ (v - 1) := by
  rw [← integral_const_mul]
  exact setIntegral_congr_fun measurableSet_Ioi fun x hx ↦
    hurwitzEvenFEPair_zero_integrand v (zero_lt_one.trans hx)

/-- **Riemann's symmetric integral for `Λ₀`, valid for EVERY `s ∈ ℂ`** (design memo row A, N1):
`completedRiemannZeta₀ s = ∫_1^∞ ψ(x) (x^{s/2 - 1} + x^{(1-s)/2 - 1}) dx`.
A classical identity (Riemann 1859); nothing here concerns the zeros of `ζ`.
conjecture1_proved = False. -/
theorem completedRiemannZeta₀_eq_integral_psi (s : ℂ) :
    completedRiemannZeta₀ s = ∫ x in Ioi (1 : ℝ),
      (psi x : ℂ) * ((x : ℂ) ^ (s / 2 - 1) + (x : ℂ) ^ ((1 - s) / 2 - 1)) := by
  have hsymm : (hurwitzEvenFEPair 0).symm = hurwitzEvenFEPair 0 := hurwitzEvenFEPair_zero_symm
  have hg : (hurwitzEvenFEPair 0).g = (hurwitzEvenFEPair 0).f := congrArg WeakFEPair.f hsymm
  have hg₀ : (hurwitzEvenFEPair 0).g₀ = (hurwitzEvenFEPair 0).f₀ := congrArg WeakFEPair.f₀ hsymm
  have hε : (hurwitzEvenFEPair 0).ε = 1 := rfl
  have hk : ((hurwitzEvenFEPair 0).k : ℂ) - s / 2 - 1 = (1 - s) / 2 - 1 := by
    show ((1 / 2 : ℝ) : ℂ) - s / 2 - 1 = (1 - s) / 2 - 1
    push_cast
    ring
  have hmain := weakFEPair_Λ₀_eq (hurwitzEvenFEPair 0) (s / 2)
  rw [hg, hg₀, hε, one_smul, hk, integral_hurwitzEvenFEPair_zero (s / 2),
    integral_hurwitzEvenFEPair_zero ((1 - s) / 2)] at hmain
  show (hurwitzEvenFEPair 0).Λ₀ (s / 2) / 2 = _
  rw [hmain, ← mul_add, mul_div_cancel_left₀ _ two_ne_zero,
    ← integral_add (integrableOn_psi_mul_cpow (s / 2)) (integrableOn_psi_mul_cpow ((1 - s) / 2))]
  simp only [mul_add]

end DBN
end -- Solutions.DBNPort.DBNXiRiemann

section -- Solutions.DBNPort.DBNGKernel
/-
Provenance: ported from DrMurphyIsIn/qrh-debruijn-newman
(https://github.com/DrMurphyIsIn/qrh-debruijn-newman),
commit b96cb435c739ef83a541b92e5f9cb53793bb0db7, file lean/dbn/DBNGKernel.lean,
which copies it byte-identically from DrMurphyIsIn/Arda (https://github.com/DrMurphyIsIn/Arda),
commit 9d224adfad0b78708dbcc4ab67d451e4b4bda859, file telperion/examples/dbn/lean/DBNGKernel.lean.
Author: Peter W. Murphy.
Licensed under the Apache License, Version 2.0 (https://www.apache.org/licenses/LICENSE-2.0);
see LICENSE and NOTICE in this repository.

Modified in this repository (Apache-2.0, section 4(b)): import paths renamed; build options added;
nine unused declarations removed (`g_eq_exp_mul_tsum_pnat`, `deriv_g`, `deriv_g'`,
`gKernelConst_nonneg`, `integrableOn_g_mul_sin`, `integrableOn_g'_mul_cos`,
`integrableOn_g'_mul_sin`, `tendsto_ofReal_g''_mul_atTop`, `dbn_g_kernel_identities`).
No statement of a kept declaration was changed. The original header below is kept verbatim; it may
mention declarations or files that this port does not include.
-/
/-
  DBNGKernel -- module C of the C2 design memo
  (telperion/docs/DESIGN_RH_dbn_H0_eq_xi_2026-09-22.md: section 5 row C, section 2 steps (5)
  and (6), section 3.3 items N3 and N5, section 5 risk notes C and D).

  The kernel of Riemann's symmetric integral in the Polymath15 variable `u` (`x = e^{4u}`),
  with `θ_k(u) := thetaMoment k u` and `ψ(x) = ∑_{n ≥ 1} e^{−πn²x}`:

    g(u)   = e^{u} ψ(e^{4u}) = e^{u} (θ₀(u) − 1)/2,
    g'(u)  = e^{u} (θ₀(u) − 1)/2 − 2π e^{5u} θ₁(u),
    g''(u) = e^{u} (θ₀(u) − 1)/2 − 12π e^{5u} θ₁(u) + 8π² e^{9u} θ₂(u).

  The closed forms come from the island's termwise derivative `hasDerivAt_thetaMoment`; no
  `tsum` is ever interchanged with an integral in this file.

  What IS proved here (axiom-clean, see AxiomGuardDBN.lean):
    * N5: `θ₀(u) − 1 = 2 ∑_{n ≥ 1} e^{−πn²e^{4u}}` (the `k = 0` sibling of
      `thetaMoment_eq_two_mul_pnat`), hence `θ₀ ≥ 1` and `g ≥ 0`,
    * the shared decay helper `abs_thetaMoment_pnat_le` (risk note C):
      `∑_{n ≥ 1} (n²)^k e^{−πn²e^{4u}} ≤ C_k exp(−(π/2) e^{4u})` for `u ≥ 0`,
    * `hasDerivAt_g : HasDerivAt g (g' u) u` and `hasDerivAt_g' : HasDerivAt g' (g'' u) u`
      (plus the complex-valued `ofReal` versions and continuity),
    * the kernel identity `g''_sub_g_eq : g'' u − g u = 8 Φ(u)` (step (5)) and the boundary value
      `g'_zero : g' 0 = −1/2` (step (6), from the differentiated theta functional equation),
    * N3: decay bounds `abs_g_le`, `abs_g'_le`, `abs_g''_le` on `u ≥ 0`,
    * `tendsto_exp_quad_mul_exp_neg_exp` / `tendsto_exp_lin_mul_exp_neg_exp`: the `atTop` limit
      behind the island majorant `integrableOn_exp_quad_mul_exp_neg_exp` (risk note D),
    * integrability on `Ioi 0`, and vanishing at `atTop`, of `g`, `g'`, `g''` (cast to `ℂ`)
      times ANY continuous complex weight of at most exponential growth, both pointwise and in
      the `Pi.mul` shape `(fun u ↦ (g u : ℂ)) * w` that `integral_Ioi_mul_deriv_eq_deriv_mul`
      consumes, with the named instances against complex `cos (z u)` and `sin (z u)`,
    * every hypothesis of the two integrations by parts of module D (both `HasDerivAt`
      families, the four `IntegrableOn` side conditions, the four boundary limits at `0⁺` and
      `+∞`), stated for arbitrary complex `z`,
    * `integral_g''_sub_g_mul_cos : ∫_0^∞ (g'' − g)(u) cos(zu) du = 8 H_0(z)`.

  What is NOT proved here: Riemann's integral for `Λ₀` (module A), the change of variables to
  `∫ g cos` (module B), the integration-by-parts identity itself (module D), or the
  representation theorem `H_0 = ξ/8` (registry node RH.dbn_H0_eq_xi, module E).  Every
  declaration below is a complete proof; the island CI word-scan and the axiom guard check this.

  SCOPE.  The C2 representation theorem is an identity between two entire functions; it is not
  RH-equivalent, and nothing in this file says anything about where the zeros of `H_t` lie.
  Nothing here proves RH.  conjecture1_proved = False.
-/

set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000

open Real MeasureTheory Set Filter Topology

namespace DBN

/-! ### The zeroth theta moment over `ℕ+` (memo item N5) -/

/-- `θ₀(u) − 1 = 2 ∑_{n ≥ 1} exp(−πn² e^{4u})`: the `k = 0` sibling of
`thetaMoment_eq_two_mul_pnat` (the `n = 0` term of the `ℤ`-sum is `1`, not `0`). -/
theorem thetaMoment_zero_sub_one_eq_two_mul_pnat (u : ℝ) :
    thetaMoment 0 u - 1 = 2 * ∑' n : ℕ+, Real.exp (-π * (n : ℝ) ^ 2 * Real.exp (4 * u)) := by
  unfold thetaMoment
  rw [tsum_int_eq_zero_add_two_mul_tsum_pnat
    (f := fun n : ℤ ↦ ((n : ℝ) ^ 2) ^ 0 * Real.exp (-π * (n : ℝ) ^ 2 * Real.exp (4 * u)))
    (fun n ↦ by simp) (summable_thetaMoment 0 u)]
  simp

/-- The theta moments are nonnegative. -/
theorem thetaMoment_nonneg (k : ℕ) (u : ℝ) : 0 ≤ thetaMoment k u :=
  tsum_nonneg fun n ↦ by positivity

/-- `θ₀(u) ≥ 1`. -/
theorem one_le_thetaMoment_zero (u : ℝ) : 1 ≤ thetaMoment 0 u := by
  have h := thetaMoment_zero_sub_one_eq_two_mul_pnat u
  have : 0 ≤ ∑' n : ℕ+, Real.exp (-π * (n : ℝ) ^ 2 * Real.exp (4 * u)) :=
    tsum_nonneg fun n ↦ (Real.exp_pos _).le
  linarith

/-! ### Decay of the `ℕ+` theta moments (the shared helper) -/

/-- The constant `C_k = ∑_{n ≥ 1} (n²)^k exp(−πn²/2)` of the theta-moment decay bound. -/
noncomputable def thetaPnatConst (k : ℕ) : ℝ :=
  ∑' n : ℕ+, ((n : ℝ) ^ 2) ^ k * Real.exp (-π * (n : ℝ) ^ 2 * (1 / 2))

theorem thetaPnatConst_nonneg (k : ℕ) : 0 ≤ thetaPnatConst k :=
  tsum_nonneg fun n ↦ by positivity

/-- **Decay of the `ℕ+` theta moments** (memo section 5, risk note C): for `u ≥ 0`,
`|∑_{n ≥ 1} (n²)^k exp(−πn² e^{4u})| ≤ C_k · exp(−(π/2) e^{4u})`. -/
theorem abs_thetaMoment_pnat_le (k : ℕ) {u : ℝ} (hu : 0 ≤ u) :
    |∑' n : ℕ+, ((n : ℝ) ^ 2) ^ k * Real.exp (-π * (n : ℝ) ^ 2 * Real.exp (4 * u))|
      ≤ thetaPnatConst k * Real.exp (-(π / 2) * Real.exp (4 * u)) := by
  have hs := summable_thetaTerm_pnat k (Real.exp_pos (4 * u))
  have hnn : 0 ≤ ∑' n : ℕ+, ((n : ℝ) ^ 2) ^ k * Real.exp (-π * (n : ℝ) ^ 2 * Real.exp (4 * u)) :=
    tsum_nonneg fun n ↦ by positivity
  rw [abs_of_nonneg hnn]
  have he : (1 : ℝ) ≤ Real.exp (4 * u) := Real.one_le_exp (by linarith)
  calc ∑' n : ℕ+, ((n : ℝ) ^ 2) ^ k * Real.exp (-π * (n : ℝ) ^ 2 * Real.exp (4 * u))
      ≤ ∑' n : ℕ+, Real.exp (-(π / 2) * Real.exp (4 * u)) *
          (((n : ℝ) ^ 2) ^ k * Real.exp (-π * (n : ℝ) ^ 2 * (1 / 2))) := by
        refine hs.tsum_le_tsum (fun n ↦ ?_)
          ((summable_thetaTerm_pnat k (by norm_num : (0 : ℝ) < 1 / 2)).mul_left _)
        have hn1 : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr n.pos
        have hn : (1 : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith
        have hexp : Real.exp (-π * (n : ℝ) ^ 2 * Real.exp (4 * u))
            ≤ Real.exp (-(π / 2) * Real.exp (4 * u)) * Real.exp (-π * (n : ℝ) ^ 2 * (1 / 2)) := by
          rw [← Real.exp_add]
          apply Real.exp_le_exp.mpr
          nlinarith [Real.pi_pos, mul_nonneg (sub_nonneg.mpr hn) (sub_nonneg.mpr he)]
        calc ((n : ℝ) ^ 2) ^ k * Real.exp (-π * (n : ℝ) ^ 2 * Real.exp (4 * u))
            ≤ ((n : ℝ) ^ 2) ^ k * (Real.exp (-(π / 2) * Real.exp (4 * u))
                * Real.exp (-π * (n : ℝ) ^ 2 * (1 / 2))) := by gcongr
          _ = _ := by ring
    _ = Real.exp (-(π / 2) * Real.exp (4 * u)) * thetaPnatConst k := tsum_mul_left
    _ = thetaPnatConst k * Real.exp (-(π / 2) * Real.exp (4 * u)) := mul_comm _ _

/-- For `k ≥ 1` and `u ≥ 0`: `θ_k(u) ≤ 2 C_k exp(−(π/2) e^{4u})`. -/
theorem thetaMoment_le_decay (k : ℕ) (hk : 0 < k) {u : ℝ} (hu : 0 ≤ u) :
    thetaMoment k u ≤ 2 * thetaPnatConst k * Real.exp (-(π / 2) * Real.exp (4 * u)) := by
  have h := abs_thetaMoment_pnat_le k hu
  rw [abs_of_nonneg (tsum_nonneg fun n ↦ by positivity)] at h
  rw [thetaMoment_eq_two_mul_pnat k hk u]
  linarith

/-- For `u ≥ 0`: `θ₀(u) − 1 ≤ 2 C₀ exp(−(π/2) e^{4u})`. -/
theorem thetaMoment_zero_sub_one_le_decay {u : ℝ} (hu : 0 ≤ u) :
    thetaMoment 0 u - 1 ≤ 2 * thetaPnatConst 0 * Real.exp (-(π / 2) * Real.exp (4 * u)) := by
  have h := abs_thetaMoment_pnat_le 0 hu
  simp only [pow_zero, one_mul] at h
  rw [abs_of_nonneg (tsum_nonneg fun n ↦ (Real.exp_pos _).le)] at h
  rw [thetaMoment_zero_sub_one_eq_two_mul_pnat u]
  linarith

/-! ### The kernel `g` and its first two derivatives -/

/-- The kernel `g(u) = e^{u} ψ(e^{4u}) = e^{u} (θ₀(u) − 1)/2` of Riemann's symmetric integral
(memo section 2; `ψ(x) = ∑_{n ≥ 1} e^{−πn²x}`).  The three kernel definitions spell `Real.pi`
(not the scoped `π`) so that the registry's `Statements.RHDefs` can mirror them verbatim. -/
noncomputable def g (u : ℝ) : ℝ := Real.exp u * (thetaMoment 0 u - 1) / 2

/-- Closed form of `g'`: `e^{u} (θ₀(u) − 1)/2 − 2π e^{5u} θ₁(u)` (see `hasDerivAt_g`). -/
noncomputable def g' (u : ℝ) : ℝ :=
  Real.exp u * (thetaMoment 0 u - 1) / 2 - 2 * Real.pi * Real.exp (5 * u) * thetaMoment 1 u

/-- Closed form of `g''`: `e^{u} (θ₀(u) − 1)/2 − 12π e^{5u} θ₁(u) + 8π² e^{9u} θ₂(u)`
(see `hasDerivAt_g'`). -/
noncomputable def g'' (u : ℝ) : ℝ :=
  Real.exp u * (thetaMoment 0 u - 1) / 2 - 12 * Real.pi * Real.exp (5 * u) * thetaMoment 1 u
    + 8 * Real.pi ^ 2 * Real.exp (9 * u) * thetaMoment 2 u


theorem g_nonneg (u : ℝ) : 0 ≤ g u := by
  have := one_le_thetaMoment_zero u
  unfold g
  have := Real.exp_pos u
  positivity

/-- **`g' = dg/du`**, from the termwise derivative `hasDerivAt_thetaMoment`. -/
theorem hasDerivAt_g (u : ℝ) : HasDerivAt g (g' u) u := by
  have h0 : HasDerivAt (thetaMoment 0) (-4 * π * Real.exp (4 * u) * thetaMoment 1 u) u :=
    hasDerivAt_thetaMoment 0 u
  have h := ((Real.hasDerivAt_exp u).mul (h0.sub_const 1)).div_const 2
  have e5 : Real.exp u * Real.exp (4 * u) = Real.exp (5 * u) := by
    rw [← Real.exp_add]; ring_nf
  refine h.congr_deriv ?_
  unfold g'
  rw [← e5]
  ring

/-- **`g'' = dg'/du`**, from the termwise derivative `hasDerivAt_thetaMoment`. -/
theorem hasDerivAt_g' (u : ℝ) : HasDerivAt g' (g'' u) u := by
  have h0 : HasDerivAt (thetaMoment 0) (-4 * π * Real.exp (4 * u) * thetaMoment 1 u) u :=
    hasDerivAt_thetaMoment 0 u
  have h1 : HasDerivAt (thetaMoment 1) (-4 * π * Real.exp (4 * u) * thetaMoment 2 u) u :=
    hasDerivAt_thetaMoment 1 u
  have hexp5 : HasDerivAt (fun x : ℝ ↦ Real.exp (5 * x)) (Real.exp (5 * u) * 5) u := by
    have := ((hasDerivAt_id u).const_mul (5 : ℝ)).exp
    simpa using this
  have hA := ((Real.hasDerivAt_exp u).mul (h0.sub_const 1)).div_const 2
  have hB := (hexp5.const_mul (2 * π)).mul h1
  have h := hA.sub hB
  have e5 : Real.exp u * Real.exp (4 * u) = Real.exp (5 * u) := by
    rw [← Real.exp_add]; ring_nf
  have e9 : Real.exp (5 * u) * Real.exp (4 * u) = Real.exp (9 * u) := by
    rw [← Real.exp_add]; ring_nf
  refine h.congr_deriv ?_
  unfold g''
  rw [← e5, ← e9, ← e5]
  ring


@[fun_prop]
theorem continuous_g : Continuous g :=
  continuous_iff_continuousAt.mpr fun u ↦ (hasDerivAt_g u).continuousAt

@[fun_prop]
theorem continuous_g' : Continuous g' :=
  continuous_iff_continuousAt.mpr fun u ↦ (hasDerivAt_g' u).continuousAt

@[fun_prop]
theorem continuous_g'' : Continuous g'' := by
  show Continuous (fun u ↦ Real.exp u * (thetaMoment 0 u - 1) / 2
    - 12 * π * Real.exp (5 * u) * thetaMoment 1 u + 8 * π ^ 2 * Real.exp (9 * u) * thetaMoment 2 u)
  fun_prop

/-! ### The kernel identity `g'' − g = 8Φ` and the boundary value `g'(0) = −1/2` -/

/-- **The kernel identity** (memo section 2, step (5)): `g''(u) − g(u) = 8 Φ(u)`. -/
theorem g''_sub_g_eq (u : ℝ) : g'' u - g u = 8 * Φ u := by
  rw [Φ_eq]
  unfold g'' g
  ring

/-- **`g'(0) = −1/2`** (memo section 2, step (6)), from the first derivative of the theta
functional equation at `u = 0`, which reads `θ₁(0) = θ₀(0)/(4π)`. -/
theorem g'_zero : g' 0 = -1 / 2 := by
  have d1 := thetaMoment_fe_deriv1 0
  simp only [mul_zero, neg_zero, Real.exp_zero, mul_one] at d1
  unfold g'
  simp only [mul_zero, Real.exp_zero, one_mul, mul_one]
  linear_combination (1 / 4 : ℝ) * d1

/-! ### Decay bounds on `u ≥ 0` (memo item N3) -/

/-- The constant `C₀ + 24π C₁ + 16π² C₂` in the decay bounds for `g'` and `g''`. -/
noncomputable def gKernelConst : ℝ :=
  thetaPnatConst 0 + 24 * π * thetaPnatConst 1 + 16 * π ^ 2 * thetaPnatConst 2


/-- **Decay of `g`**: for `u ≥ 0`, `|g(u)| ≤ C₀ e^{u} exp(−(π/2) e^{4u})`. -/
theorem abs_g_le {u : ℝ} (hu : 0 ≤ u) :
    |g u| ≤ thetaPnatConst 0 * (Real.exp u * Real.exp (-(π / 2) * Real.exp (4 * u))) := by
  have h1 := thetaMoment_zero_sub_one_le_decay hu
  rw [abs_of_nonneg (g_nonneg u)]
  unfold g
  calc Real.exp u * (thetaMoment 0 u - 1) / 2
      ≤ Real.exp u * (2 * thetaPnatConst 0 * Real.exp (-(π / 2) * Real.exp (4 * u))) / 2 := by
        gcongr
    _ = thetaPnatConst 0 * (Real.exp u * Real.exp (-(π / 2) * Real.exp (4 * u))) := by ring

/-- **Decay of `g'`**: for `u ≥ 0`, `|g'(u)| ≤ gKernelConst · e^{5u} exp(−(π/2) e^{4u})`. -/
theorem abs_g'_le {u : ℝ} (hu : 0 ≤ u) :
    |g' u| ≤ gKernelConst * (Real.exp (5 * u) * Real.exp (-(π / 2) * Real.exp (4 * u))) := by
  set E := Real.exp (-(π / 2) * Real.exp (4 * u)) with hE
  have hE0 : 0 < E := Real.exp_pos _
  have h0 := thetaMoment_zero_sub_one_le_decay hu
  have h0n : 0 ≤ thetaMoment 0 u - 1 := by linarith [one_le_thetaMoment_zero u]
  have h1 := thetaMoment_le_decay 1 one_pos hu
  have h1n := thetaMoment_nonneg 1 u
  have hC0 := thetaPnatConst_nonneg 0
  have hC1 := thetaPnatConst_nonneg 1
  have hC2 := thetaPnatConst_nonneg 2
  have h15 : Real.exp u ≤ Real.exp (5 * u) := Real.exp_le_exp.mpr (by linarith)
  have hX : 0 ≤ Real.exp (5 * u) * E := by positivity
  have hA : Real.exp u * (thetaMoment 0 u - 1) / 2 ≤ thetaPnatConst 0 * (Real.exp (5 * u) * E) := by
    calc Real.exp u * (thetaMoment 0 u - 1) / 2 ≤ Real.exp u * (2 * thetaPnatConst 0 * E) / 2 := by
          gcongr
      _ = thetaPnatConst 0 * (Real.exp u * E) := by ring
      _ ≤ thetaPnatConst 0 * (Real.exp (5 * u) * E) := by gcongr
  have hB : 2 * π * Real.exp (5 * u) * thetaMoment 1 u
      ≤ 4 * π * thetaPnatConst 1 * (Real.exp (5 * u) * E) := by
    calc 2 * π * Real.exp (5 * u) * thetaMoment 1 u
        ≤ 2 * π * Real.exp (5 * u) * (2 * thetaPnatConst 1 * E) := by gcongr
      _ = 4 * π * thetaPnatConst 1 * (Real.exp (5 * u) * E) := by ring
  have hA0 : 0 ≤ Real.exp u * (thetaMoment 0 u - 1) / 2 := by positivity
  have hB0 : 0 ≤ 2 * π * Real.exp (5 * u) * thetaMoment 1 u := by positivity
  have hK : thetaPnatConst 0 + 4 * π * thetaPnatConst 1 ≤ gKernelConst := by
    have := mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 20) Real.pi_pos.le) hC1
    have := mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 16) (sq_nonneg π)) hC2
    unfold gKernelConst
    linarith
  unfold g'
  calc |Real.exp u * (thetaMoment 0 u - 1) / 2 - 2 * π * Real.exp (5 * u) * thetaMoment 1 u|
      ≤ |Real.exp u * (thetaMoment 0 u - 1) / 2| + |2 * π * Real.exp (5 * u) * thetaMoment 1 u| :=
        abs_sub _ _
    _ = Real.exp u * (thetaMoment 0 u - 1) / 2 + 2 * π * Real.exp (5 * u) * thetaMoment 1 u := by
        rw [abs_of_nonneg hA0, abs_of_nonneg hB0]
    _ ≤ thetaPnatConst 0 * (Real.exp (5 * u) * E)
          + 4 * π * thetaPnatConst 1 * (Real.exp (5 * u) * E) := add_le_add hA hB
    _ = (thetaPnatConst 0 + 4 * π * thetaPnatConst 1) * (Real.exp (5 * u) * E) := by ring
    _ ≤ gKernelConst * (Real.exp (5 * u) * E) := mul_le_mul_of_nonneg_right hK hX

/-- **Decay of `g''`**: for `u ≥ 0`, `|g''(u)| ≤ gKernelConst · e^{9u} exp(−(π/2) e^{4u})`. -/
theorem abs_g''_le {u : ℝ} (hu : 0 ≤ u) :
    |g'' u| ≤ gKernelConst * (Real.exp (9 * u) * Real.exp (-(π / 2) * Real.exp (4 * u))) := by
  set E := Real.exp (-(π / 2) * Real.exp (4 * u)) with hE
  have hE0 : 0 < E := Real.exp_pos _
  have h0 := thetaMoment_zero_sub_one_le_decay hu
  have h0n : 0 ≤ thetaMoment 0 u - 1 := by linarith [one_le_thetaMoment_zero u]
  have h1 := thetaMoment_le_decay 1 one_pos hu
  have h1n := thetaMoment_nonneg 1 u
  have h2 := thetaMoment_le_decay 2 two_pos hu
  have h2n := thetaMoment_nonneg 2 u
  have hC0 := thetaPnatConst_nonneg 0
  have hC1 := thetaPnatConst_nonneg 1
  have hC2 := thetaPnatConst_nonneg 2
  have h19 : Real.exp u ≤ Real.exp (9 * u) := Real.exp_le_exp.mpr (by linarith)
  have h59 : Real.exp (5 * u) ≤ Real.exp (9 * u) := Real.exp_le_exp.mpr (by linarith)
  have hX : 0 ≤ Real.exp (9 * u) * E := by positivity
  have hA : Real.exp u * (thetaMoment 0 u - 1) / 2 ≤ thetaPnatConst 0 * (Real.exp (9 * u) * E) := by
    calc Real.exp u * (thetaMoment 0 u - 1) / 2 ≤ Real.exp u * (2 * thetaPnatConst 0 * E) / 2 := by
          gcongr
      _ = thetaPnatConst 0 * (Real.exp u * E) := by ring
      _ ≤ thetaPnatConst 0 * (Real.exp (9 * u) * E) := by gcongr
  have hB : 12 * π * Real.exp (5 * u) * thetaMoment 1 u
      ≤ 24 * π * thetaPnatConst 1 * (Real.exp (9 * u) * E) := by
    calc 12 * π * Real.exp (5 * u) * thetaMoment 1 u
        ≤ 12 * π * Real.exp (9 * u) * (2 * thetaPnatConst 1 * E) := by gcongr
      _ = 24 * π * thetaPnatConst 1 * (Real.exp (9 * u) * E) := by ring
  have hC : 8 * π ^ 2 * Real.exp (9 * u) * thetaMoment 2 u
      ≤ 16 * π ^ 2 * thetaPnatConst 2 * (Real.exp (9 * u) * E) := by
    calc 8 * π ^ 2 * Real.exp (9 * u) * thetaMoment 2 u
        ≤ 8 * π ^ 2 * Real.exp (9 * u) * (2 * thetaPnatConst 2 * E) := by gcongr
      _ = 16 * π ^ 2 * thetaPnatConst 2 * (Real.exp (9 * u) * E) := by ring
  have hA0 : 0 ≤ Real.exp u * (thetaMoment 0 u - 1) / 2 := by positivity
  have hB0 : 0 ≤ 12 * π * Real.exp (5 * u) * thetaMoment 1 u := by positivity
  have hC0' : 0 ≤ 8 * π ^ 2 * Real.exp (9 * u) * thetaMoment 2 u := by positivity
  unfold g''
  calc |Real.exp u * (thetaMoment 0 u - 1) / 2 - 12 * π * Real.exp (5 * u) * thetaMoment 1 u
        + 8 * π ^ 2 * Real.exp (9 * u) * thetaMoment 2 u|
      ≤ |Real.exp u * (thetaMoment 0 u - 1) / 2 - 12 * π * Real.exp (5 * u) * thetaMoment 1 u|
        + |8 * π ^ 2 * Real.exp (9 * u) * thetaMoment 2 u| := abs_add_le _ _
    _ ≤ (|Real.exp u * (thetaMoment 0 u - 1) / 2| + |12 * π * Real.exp (5 * u) * thetaMoment 1 u|)
        + |8 * π ^ 2 * Real.exp (9 * u) * thetaMoment 2 u| := by gcongr; exact abs_sub _ _
    _ = Real.exp u * (thetaMoment 0 u - 1) / 2 + 12 * π * Real.exp (5 * u) * thetaMoment 1 u
        + 8 * π ^ 2 * Real.exp (9 * u) * thetaMoment 2 u := by
        rw [abs_of_nonneg hA0, abs_of_nonneg hB0, abs_of_nonneg hC0']
    _ ≤ thetaPnatConst 0 * (Real.exp (9 * u) * E)
          + 24 * π * thetaPnatConst 1 * (Real.exp (9 * u) * E)
          + 16 * π ^ 2 * thetaPnatConst 2 * (Real.exp (9 * u) * E) :=
        add_le_add (add_le_add hA hB) hC
    _ = gKernelConst * (Real.exp (9 * u) * E) := by unfold gKernelConst; ring

/-! ### The `atTop` limit shared by all boundary terms (extracted from the island's majorant) -/

/-- `exp(a u² + b u) · exp(−(π/2) e^{4u}) → 0` as `u → ∞`, for every `a, b` (the `Tendsto` form
of the argument inside `integrableOn_exp_quad_mul_exp_neg_exp`). -/
theorem tendsto_exp_quad_mul_exp_neg_exp (a b : ℝ) :
    Tendsto (fun u : ℝ ↦ Real.exp (a * u ^ 2 + b * u) * Real.exp (-(π / 2) * Real.exp (4 * u)))
      atTop (𝓝 0) := by
  have hfun : (fun u : ℝ ↦ Real.exp (a * u ^ 2 + b * u) * Real.exp (-(π / 2) * Real.exp (4 * u)))
      = Real.exp ∘ fun u ↦ a * u ^ 2 + b * u + -(π / 2) * Real.exp (4 * u) := by
    funext u; simp only [Function.comp, ← Real.exp_add]
  rw [hfun]
  refine Real.tendsto_exp_atBot.comp ?_
  have hfact : (fun u : ℝ ↦ a * u ^ 2 + b * u + -(π / 2) * Real.exp (4 * u))
      = fun u ↦ Real.exp (4 * u) *
          (a * (u ^ 2 * Real.exp (-(4 * u))) + b * (u * Real.exp (-(4 * u))) - π / 2) := by
    funext u
    rw [Real.exp_neg]
    field_simp
    ring
  rw [hfact]
  have h4 : Tendsto (fun u : ℝ ↦ 4 * u) atTop atTop := tendsto_id.const_mul_atTop (by norm_num)
  apply Filter.Tendsto.atTop_mul_neg (by linarith [Real.pi_pos] : -(π / 2) < 0)
  · exact Real.tendsto_exp_atTop.comp h4
  · have h2 : Tendsto (fun u : ℝ ↦ u ^ 2 * Real.exp (-(4 * u))) atTop (𝓝 0) := by
      have := ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 2).comp h4).const_mul (1 / 16)
      rw [mul_zero] at this
      refine this.congr fun u ↦ ?_
      simp only [Function.comp]
      ring
    have h1 : Tendsto (fun u : ℝ ↦ u * Real.exp (-(4 * u))) atTop (𝓝 0) := by
      have := ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp h4).const_mul (1 / 4)
      rw [mul_zero] at this
      refine this.congr fun u ↦ ?_
      simp only [Function.comp]
      ring
    have := ((h2.const_mul a).add (h1.const_mul b)).sub_const (π / 2)
    simpa using this

/-- `exp(b u) · exp(−(π/2) e^{4u}) → 0` as `u → ∞` (memo section 5, risk note D). -/
theorem tendsto_exp_lin_mul_exp_neg_exp (b : ℝ) :
    Tendsto (fun u : ℝ ↦ Real.exp (b * u) * Real.exp (-(π / 2) * Real.exp (4 * u)))
      atTop (𝓝 0) := by
  simpa using tendsto_exp_quad_mul_exp_neg_exp 0 b

/-! ### Generic integrability and vanishing at infinity against exponential weights -/

/-- A continuous complex function dominated on `[0, ∞)` by `C e^{bu} exp(−(π/2) e^{4u})`, times a
continuous weight of at most exponential growth `A e^{Bu}`, is integrable on `(0, ∞)`. -/
theorem integrableOn_superExp_mul {f w : ℝ → ℂ} (hf : Continuous f) (hw : Continuous w)
    {C b A B : ℝ}
    (hfb : ∀ u, 0 ≤ u → ‖f u‖ ≤ C * (Real.exp (b * u) * Real.exp (-(π / 2) * Real.exp (4 * u))))
    (hwb : ∀ u, 0 ≤ u → ‖w u‖ ≤ A * Real.exp (B * u)) :
    IntegrableOn (fun u ↦ f u * w u) (Ioi 0) := by
  have hg := (integrableOn_exp_quad_mul_exp_neg_exp 0 (b + B)).const_mul (C * A)
  refine hg.mono' (hf.mul hw).aestronglyMeasurable ?_
  rw [ae_restrict_iff' measurableSet_Ioi]
  refine Eventually.of_forall fun u hu ↦ ?_
  have hu0 : (0 : ℝ) ≤ u := le_of_lt hu
  show ‖f u * w u‖ ≤ C * A * (Real.exp (0 * u ^ 2 + (b + B) * u)
    * Real.exp (-(π / 2) * Real.exp (4 * u)))
  rw [norm_mul]
  calc ‖f u‖ * ‖w u‖
      ≤ (C * (Real.exp (b * u) * Real.exp (-(π / 2) * Real.exp (4 * u))))
          * (A * Real.exp (B * u)) :=
        mul_le_mul (hfb u hu0) (hwb u hu0) (norm_nonneg _) ((norm_nonneg _).trans (hfb u hu0))
    _ = C * A * (Real.exp (0 * u ^ 2 + (b + B) * u) * Real.exp (-(π / 2) * Real.exp (4 * u))) := by
        rw [show 0 * u ^ 2 + (b + B) * u = b * u + B * u by ring, Real.exp_add]
        ring

/-- A complex function dominated on `[0, ∞)` by `C e^{bu} exp(−(π/2) e^{4u})`, times a weight of
at most exponential growth `A e^{Bu}`, tends to `0` at `+∞`. -/
theorem tendsto_superExp_mul_atTop {f w : ℝ → ℂ} {C b A B : ℝ}
    (hfb : ∀ u, 0 ≤ u → ‖f u‖ ≤ C * (Real.exp (b * u) * Real.exp (-(π / 2) * Real.exp (4 * u))))
    (hwb : ∀ u, 0 ≤ u → ‖w u‖ ≤ A * Real.exp (B * u)) :
    Tendsto (fun u ↦ f u * w u) atTop (𝓝 0) := by
  have hlim := (tendsto_exp_lin_mul_exp_neg_exp (b + B)).const_mul (C * A)
  rw [mul_zero] at hlim
  refine squeeze_zero_norm' ?_ hlim
  filter_upwards [eventually_ge_atTop 0] with u hu
  rw [norm_mul]
  calc ‖f u‖ * ‖w u‖
      ≤ (C * (Real.exp (b * u) * Real.exp (-(π / 2) * Real.exp (4 * u))))
          * (A * Real.exp (B * u)) :=
        mul_le_mul (hfb u hu) (hwb u hu) (norm_nonneg _) ((norm_nonneg _).trans (hfb u hu))
    _ = C * A * (Real.exp ((b + B) * u) * Real.exp (-(π / 2) * Real.exp (4 * u))) := by
        rw [add_mul, Real.exp_add]
        ring

/-- `‖cos(z u)‖ ≤ 1 · e^{‖z‖ u}` for `u ≥ 0` (the exponential-weight form used below). -/
theorem norm_cos_mul_ofReal_le (z : ℂ) {u : ℝ} (hu : 0 ≤ u) :
    ‖Complex.cos (z * u)‖ ≤ 1 * Real.exp (‖z‖ * u) := by
  rw [one_mul]
  refine (norm_cos_le_exp_norm _).trans ?_
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hu]

/-- `‖sin(z u)‖ ≤ 1 · e^{‖z‖ u}` for `u ≥ 0`. -/
theorem norm_sin_mul_ofReal_le (z : ℂ) {u : ℝ} (hu : 0 ≤ u) :
    ‖Complex.sin (z * u)‖ ≤ 1 * Real.exp (‖z‖ * u) := by
  rw [one_mul]
  refine (norm_sin_le_exp_norm _).trans ?_
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hu]

/-! ### The complexified kernels -/

theorem hasDerivAt_ofReal_g (u : ℝ) :
    HasDerivAt (fun x : ℝ ↦ ((g x : ℝ) : ℂ)) ((g' u : ℝ) : ℂ) u :=
  (hasDerivAt_g u).ofReal_comp

theorem hasDerivAt_ofReal_g' (u : ℝ) :
    HasDerivAt (fun x : ℝ ↦ ((g' x : ℝ) : ℂ)) ((g'' u : ℝ) : ℂ) u :=
  (hasDerivAt_g' u).ofReal_comp

@[fun_prop]
theorem continuous_ofReal_g : Continuous (fun u : ℝ ↦ ((g u : ℝ) : ℂ)) :=
  Complex.continuous_ofReal.comp continuous_g

@[fun_prop]
theorem continuous_ofReal_g' : Continuous (fun u : ℝ ↦ ((g' u : ℝ) : ℂ)) :=
  Complex.continuous_ofReal.comp continuous_g'

@[fun_prop]
theorem continuous_ofReal_g'' : Continuous (fun u : ℝ ↦ ((g'' u : ℝ) : ℂ)) :=
  Complex.continuous_ofReal.comp continuous_g''

theorem norm_ofReal_g_le {u : ℝ} (hu : 0 ≤ u) :
    ‖((g u : ℝ) : ℂ)‖
      ≤ thetaPnatConst 0 * (Real.exp (1 * u) * Real.exp (-(π / 2) * Real.exp (4 * u))) := by
  rw [Complex.norm_real, Real.norm_eq_abs, one_mul]
  exact abs_g_le hu

theorem norm_ofReal_g'_le {u : ℝ} (hu : 0 ≤ u) :
    ‖((g' u : ℝ) : ℂ)‖
      ≤ gKernelConst * (Real.exp (5 * u) * Real.exp (-(π / 2) * Real.exp (4 * u))) := by
  rw [Complex.norm_real, Real.norm_eq_abs]
  exact abs_g'_le hu

theorem norm_ofReal_g''_le {u : ℝ} (hu : 0 ≤ u) :
    ‖((g'' u : ℝ) : ℂ)‖
      ≤ gKernelConst * (Real.exp (9 * u) * Real.exp (-(π / 2) * Real.exp (4 * u))) := by
  rw [Complex.norm_real, Real.norm_eq_abs]
  exact abs_g''_le hu

/-! ### Integrability against exponentially bounded weights (pointwise and `Pi.mul` shapes) -/

theorem integrableOn_g_mul {w : ℝ → ℂ} (hw : Continuous w) {A B : ℝ}
    (hwb : ∀ u, 0 ≤ u → ‖w u‖ ≤ A * Real.exp (B * u)) :
    IntegrableOn (fun u ↦ ((g u : ℝ) : ℂ) * w u) (Ioi 0) :=
  integrableOn_superExp_mul continuous_ofReal_g hw (fun _ hu ↦ norm_ofReal_g_le hu) hwb

theorem integrableOn_g'_mul {w : ℝ → ℂ} (hw : Continuous w) {A B : ℝ}
    (hwb : ∀ u, 0 ≤ u → ‖w u‖ ≤ A * Real.exp (B * u)) :
    IntegrableOn (fun u ↦ ((g' u : ℝ) : ℂ) * w u) (Ioi 0) :=
  integrableOn_superExp_mul continuous_ofReal_g' hw (fun _ hu ↦ norm_ofReal_g'_le hu) hwb

theorem integrableOn_g''_mul {w : ℝ → ℂ} (hw : Continuous w) {A B : ℝ}
    (hwb : ∀ u, 0 ≤ u → ‖w u‖ ≤ A * Real.exp (B * u)) :
    IntegrableOn (fun u ↦ ((g'' u : ℝ) : ℂ) * w u) (Ioi 0) :=
  integrableOn_superExp_mul continuous_ofReal_g'' hw (fun _ hu ↦ norm_ofReal_g''_le hu) hwb

/-- `Pi.mul` shape of `integrableOn_g_mul`, as consumed by `integral_Ioi_mul_deriv_eq_deriv_mul`. -/
theorem integrableOn_ofReal_g_mul_pi {w : ℝ → ℂ} (hw : Continuous w) {A B : ℝ}
    (hwb : ∀ u, 0 ≤ u → ‖w u‖ ≤ A * Real.exp (B * u)) :
    IntegrableOn ((fun u ↦ ((g u : ℝ) : ℂ)) * w) (Ioi 0) :=
  integrableOn_g_mul hw hwb

/-- `Pi.mul` shape of `integrableOn_g'_mul`. -/
theorem integrableOn_ofReal_g'_mul_pi {w : ℝ → ℂ} (hw : Continuous w) {A B : ℝ}
    (hwb : ∀ u, 0 ≤ u → ‖w u‖ ≤ A * Real.exp (B * u)) :
    IntegrableOn ((fun u ↦ ((g' u : ℝ) : ℂ)) * w) (Ioi 0) :=
  integrableOn_g'_mul hw hwb

/-- `Pi.mul` shape of `integrableOn_g''_mul`. -/
theorem integrableOn_ofReal_g''_mul_pi {w : ℝ → ℂ} (hw : Continuous w) {A B : ℝ}
    (hwb : ∀ u, 0 ≤ u → ‖w u‖ ≤ A * Real.exp (B * u)) :
    IntegrableOn ((fun u ↦ ((g'' u : ℝ) : ℂ)) * w) (Ioi 0) :=
  integrableOn_g''_mul hw hwb

/-- `g(u) cos(zu)` is integrable on `(0, ∞)` for every complex `z`. -/
theorem integrableOn_g_mul_cos (z : ℂ) :
    IntegrableOn (fun u ↦ ((g u : ℝ) : ℂ) * Complex.cos (z * u)) (Ioi 0) :=
  integrableOn_g_mul (by fun_prop) fun _ hu ↦ norm_cos_mul_ofReal_le z hu


/-- `g''(u) cos(zu)` is integrable on `(0, ∞)` for every complex `z`. -/
theorem integrableOn_g''_mul_cos (z : ℂ) :
    IntegrableOn (fun u ↦ ((g'' u : ℝ) : ℂ) * Complex.cos (z * u)) (Ioi 0) :=
  integrableOn_g''_mul (by fun_prop) fun _ hu ↦ norm_cos_mul_ofReal_le z hu

/-! ### Vanishing at `+∞` against exponentially bounded weights (the `atTop` boundary terms) -/

theorem tendsto_ofReal_g_mul_atTop {w : ℝ → ℂ} {A B : ℝ}
    (hwb : ∀ u, 0 ≤ u → ‖w u‖ ≤ A * Real.exp (B * u)) :
    Tendsto ((fun u ↦ ((g u : ℝ) : ℂ)) * w) atTop (𝓝 0) :=
  tendsto_superExp_mul_atTop (fun _ hu ↦ norm_ofReal_g_le hu) hwb

theorem tendsto_ofReal_g'_mul_atTop {w : ℝ → ℂ} {A B : ℝ}
    (hwb : ∀ u, 0 ≤ u → ‖w u‖ ≤ A * Real.exp (B * u)) :
    Tendsto ((fun u ↦ ((g' u : ℝ) : ℂ)) * w) atTop (𝓝 0) :=
  tendsto_superExp_mul_atTop (fun _ hu ↦ norm_ofReal_g'_le hu) hwb


/-! ### Limits at `0⁺` (continuity) -/

theorem tendsto_ofReal_g_mul_nhdsGT {w : ℝ → ℂ} (hw : Continuous w) :
    Tendsto ((fun u ↦ ((g u : ℝ) : ℂ)) * w) (𝓝[>] 0) (𝓝 (((g 0 : ℝ) : ℂ) * w 0)) :=
  ((continuous_ofReal_g.mul hw).tendsto 0).mono_left nhdsWithin_le_nhds

theorem tendsto_ofReal_g'_mul_nhdsGT {w : ℝ → ℂ} (hw : Continuous w) :
    Tendsto ((fun u ↦ ((g' u : ℝ) : ℂ)) * w) (𝓝[>] 0) (𝓝 (((g' 0 : ℝ) : ℂ) * w 0)) :=
  ((continuous_ofReal_g'.mul hw).tendsto 0).mono_left nhdsWithin_le_nhds

/-! ### The side conditions of the two integrations by parts (consumed by module D)

Module D applies `integral_Ioi_mul_deriv_eq_deriv_mul` twice on `Ioi 0` with `z : ℂ` fixed:

* IBP-1: `u = (g · : ℂ)`, `u' = (g' · : ℂ)`, `v = −sin(z·)·z`, `v' = −(cos(z·)·z)·z`
  (so `v' = −z² cos(z·)`), boundary values `0` at `0⁺` and at `+∞`;
* IBP-2: `u = (g' · : ℂ)`, `u' = (g'' · : ℂ)`, `v = cos(z·)`, `v' = −sin(z·)·z`,
  boundary values `g'(0)` at `0⁺` and `0` at `+∞`.

Every hypothesis of both applications is stated below in exactly the `Pi.mul` shape of that
lemma, so the IBP module is pure assembly. -/

/-- `d/du cos(zu) = −sin(zu) · z` for real `u` and complex `z`. -/
theorem hasDerivAt_cos_mul_ofReal (z : ℂ) (u : ℝ) :
    HasDerivAt (fun x : ℝ ↦ Complex.cos (z * x)) (-Complex.sin (z * u) * z) u := by
  have hin : HasDerivAt (fun x : ℝ ↦ z * (x : ℂ)) z u := by
    simpa using ((hasDerivAt_id u).ofReal_comp).const_mul z
  exact (Complex.hasDerivAt_cos (z * u)).comp u hin

/-- `d/du (−sin(zu) · z) = −(cos(zu) · z) · z` for real `u` and complex `z`. -/
theorem hasDerivAt_neg_sin_mul_ofReal_mul (z : ℂ) (u : ℝ) :
    HasDerivAt (fun x : ℝ ↦ -Complex.sin (z * x) * z) (-(Complex.cos (z * u) * z) * z) u := by
  have hin : HasDerivAt (fun x : ℝ ↦ z * (x : ℂ)) z u := by
    simpa using ((hasDerivAt_id u).ofReal_comp).const_mul z
  exact (((Complex.hasDerivAt_sin (z * u)).comp u hin).neg).mul_const z

/-- `‖−sin(zu) · z‖ ≤ ‖z‖ e^{‖z‖u}` for `u ≥ 0`. -/
theorem norm_neg_sin_mul_ofReal_mul_le (z : ℂ) {u : ℝ} (hu : 0 ≤ u) :
    ‖-Complex.sin (z * u) * z‖ ≤ ‖z‖ * Real.exp (‖z‖ * u) := by
  have h := norm_sin_mul_ofReal_le z hu
  rw [one_mul] at h
  rw [norm_mul, norm_neg]
  calc ‖Complex.sin (z * u)‖ * ‖z‖ ≤ Real.exp (‖z‖ * u) * ‖z‖ := by gcongr
    _ = ‖z‖ * Real.exp (‖z‖ * u) := mul_comm _ _

/-- `‖−(cos(zu) · z) · z‖ ≤ ‖z‖² e^{‖z‖u}` for `u ≥ 0`. -/
theorem norm_neg_cos_mul_ofReal_mul_mul_le (z : ℂ) {u : ℝ} (hu : 0 ≤ u) :
    ‖-(Complex.cos (z * u) * z) * z‖ ≤ ‖z‖ ^ 2 * Real.exp (‖z‖ * u) := by
  have h := norm_cos_mul_ofReal_le z hu
  rw [one_mul] at h
  rw [norm_mul, norm_neg, norm_mul]
  calc ‖Complex.cos (z * u)‖ * ‖z‖ * ‖z‖ ≤ Real.exp (‖z‖ * u) * ‖z‖ * ‖z‖ := by gcongr
    _ = ‖z‖ ^ 2 * Real.exp (‖z‖ * u) := by ring

/-- IBP-1, `IntegrableOn (u * v')`: `g · (−(cos(z·)·z)·z)`. -/
theorem integrableOn_ofReal_g_mul_cos_deriv2 (z : ℂ) :
    IntegrableOn ((fun u ↦ ((g u : ℝ) : ℂ)) * fun x : ℝ ↦ -(Complex.cos (z * x) * z) * z)
      (Ioi 0) :=
  integrableOn_ofReal_g_mul_pi (by fun_prop) fun _ hu ↦ norm_neg_cos_mul_ofReal_mul_mul_le z hu

/-- IBP-1 `IntegrableOn (u' * v)` and IBP-2 `IntegrableOn (u * v')`: `g' · (−sin(z·)·z)`. -/
theorem integrableOn_ofReal_g'_mul_cos_deriv (z : ℂ) :
    IntegrableOn ((fun u ↦ ((g' u : ℝ) : ℂ)) * fun x : ℝ ↦ -Complex.sin (z * x) * z) (Ioi 0) :=
  integrableOn_ofReal_g'_mul_pi (by fun_prop) fun _ hu ↦ norm_neg_sin_mul_ofReal_mul_le z hu

/-- IBP-2, `IntegrableOn (u' * v)`: `g'' · cos(z·)`. -/
theorem integrableOn_ofReal_g''_mul_cos_pi (z : ℂ) :
    IntegrableOn ((fun u ↦ ((g'' u : ℝ) : ℂ)) * fun x : ℝ ↦ Complex.cos (z * x)) (Ioi 0) :=
  integrableOn_ofReal_g''_mul_pi (by fun_prop) fun _ hu ↦ norm_cos_mul_ofReal_le z hu

/-- IBP-1 boundary term at `0⁺`: `g(u) · (−sin(zu)·z) → 0`. -/
theorem tendsto_ofReal_g_mul_cos_deriv_nhdsGT (z : ℂ) :
    Tendsto ((fun u ↦ ((g u : ℝ) : ℂ)) * fun x : ℝ ↦ -Complex.sin (z * x) * z) (𝓝[>] 0) (𝓝 0) := by
  have h := tendsto_ofReal_g_mul_nhdsGT (w := fun x : ℝ ↦ -Complex.sin (z * x) * z) (by fun_prop)
  simpa using h

/-- IBP-1 boundary term at `+∞`: `g(u) · (−sin(zu)·z) → 0`. -/
theorem tendsto_ofReal_g_mul_cos_deriv_atTop (z : ℂ) :
    Tendsto ((fun u ↦ ((g u : ℝ) : ℂ)) * fun x : ℝ ↦ -Complex.sin (z * x) * z) atTop (𝓝 0) :=
  tendsto_ofReal_g_mul_atTop fun _ hu ↦ norm_neg_sin_mul_ofReal_mul_le z hu

/-- IBP-2 boundary term at `0⁺`: `g'(u) · cos(zu) → g'(0)`. -/
theorem tendsto_ofReal_g'_mul_cos_nhdsGT (z : ℂ) :
    Tendsto ((fun u ↦ ((g' u : ℝ) : ℂ)) * fun x : ℝ ↦ Complex.cos (z * x)) (𝓝[>] 0)
      (𝓝 ((g' 0 : ℝ) : ℂ)) := by
  have h := tendsto_ofReal_g'_mul_nhdsGT (w := fun x : ℝ ↦ Complex.cos (z * x)) (by fun_prop)
  simpa using h

/-- IBP-2 boundary term at `+∞`: `g'(u) · cos(zu) → 0`. -/
theorem tendsto_ofReal_g'_mul_cos_atTop (z : ℂ) :
    Tendsto ((fun u ↦ ((g' u : ℝ) : ℂ)) * fun x : ℝ ↦ Complex.cos (z * x)) atTop (𝓝 0) :=
  tendsto_ofReal_g'_mul_atTop fun _ hu ↦ norm_cos_mul_ofReal_le z hu

/-! ### The kernel identity against `cos(zu)`: the bridge to `H_0` -/

/-- `∫_0^∞ (g'' − g)(u) cos(zu) du = 8 H_0(z)` for every complex `z` (pointwise kernel identity
`g''_sub_g_eq`, and `e^{0 · u²} = 1` in `HIntegrand 0`). -/
theorem integral_g''_sub_g_mul_cos (z : ℂ) :
    ∫ u in Ioi (0 : ℝ), ((g'' u - g u : ℝ) : ℂ) * Complex.cos (z * u) = 8 * H 0 z := by
  unfold H HIntegrand
  rw [← integral_const_mul]
  congr 1
  funext u
  rw [g''_sub_g_eq]
  simp only [zero_mul, Real.exp_zero, Complex.ofReal_one, one_mul]
  push_cast
  ring

end DBN

end -- Solutions.DBNPort.DBNGKernel

section -- Solutions.DBNPort.DBNXiCos
/-
Provenance: ported from DrMurphyIsIn/qrh-debruijn-newman
(https://github.com/DrMurphyIsIn/qrh-debruijn-newman),
commit b96cb435c739ef83a541b92e5f9cb53793bb0db7, file lean/dbn/DBNXiCos.lean,
which copies it byte-identically from DrMurphyIsIn/Arda (https://github.com/DrMurphyIsIn/Arda),
commit 9d224adfad0b78708dbcc4ab67d451e4b4bda859, file telperion/examples/dbn/lean/DBNXiCos.lean.
Author: Peter W. Murphy.
Licensed under the Apache License, Version 2.0 (https://www.apache.org/licenses/LICENSE-2.0);
see LICENSE and NOTICE in this repository.

Modified in this repository (Apache-2.0, section 4(b)): import paths renamed; build options added;
the proof of `image_exp_four_mul_Ioi` repaired for a newer Mathlib.
No statement of a kept declaration was changed. The original header below is kept verbatim; it may
mention declarations or files that this port does not include.
-/
/-
  DBNXiCos -- Route C / C2, module B of the design memo
  telperion/docs/DESIGN_RH_dbn_H0_eq_xi_2026-09-22.md (section 2 step (3), section 5 row B).

  The change of variables `x = e^{4u}` in Riemann's symmetric integral (module A,
  `completedRiemannZeta₀_eq_integral_psi`), evaluated at `s = 1/2 + iz/2`:

    completedRiemannZeta₀ (1/2 + iz/2) = 8 ∫_0^∞ g(u) cos(zu) du        for EVERY z ∈ ℂ,

  where `g(u) = e^{u} ψ(e^{4u})` is module C's kernel `DBN.g`.  Module C defines `g` in the closed
  form `e^{u} (θ₀(u) − 1)/2`; `g_eq_exp_mul_psi` identifies the two, so `g` is declared exactly
  once on the island.

  What IS proved here (axiom-clean, see AxiomGuardDBN.lean):
    * `g_eq_thetaMoment` (definitional) and `g_eq_exp_mul_psi : g u = e^{u} ψ(e^{4u})`;
    * the substitution `u ↦ e^{4u}` maps `(0, ∞)` bijectively onto `(1, ∞)` and, for ANY
      `G : ℝ → E` (no integrability hypothesis), `∫_{(1,∞)} G = ∫_{(0,∞)} 4 e^{4u} G(e^{4u}) du`
      (`integral_Ioi_one_eq_integral_exp_four_mul`, from Mathlib's one-dimensional Jacobian
      formula `integral_image_eq_integral_abs_deriv_smul`);
    * `((e^{r} : ℝ) : ℂ)^w = exp(r w)` for real `r` and complex `w` (`ofReal_exp_cpow`);
    * the pointwise integrand identity: at `x = e^{4u}` and `s = 1/2 + iz/2`,
      `4 e^{4u} ψ(x) (x^{s/2−1} + x^{(1−s)/2−1}) = 8 g(u) cos(zu)` (`xiCos_integrand`), because
      `4u + 4u(s/2 − 1) = u + izu`, `4u + 4u((1−s)/2 − 1) = u − izu`, and
      `e^{izu} + e^{−izu} = 2 cos(zu)`;
    * `completedRiemannZeta₀_half_add_eq`: the displayed formula above.

  SCOPE.  A classical change of variables (Riemann 1859; Titchmarsh, The Theory of the Riemann
  Zeta-Function, 2nd ed., section 10.1; Polymath15 arXiv:1904.12438 eq. (3)).  It is one
  input to the representation theorem H_0 = ξ/8 (registry node RH.dbn_H0_eq_xi, assembled in
  DBNXi.lean), which is an identity between two entire functions and is not RH-equivalent.
  Nothing here says anything about where the zeros of ζ, ξ or H_t lie.  Nothing here proves RH.
  conjecture1_proved = False.
-/

set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000

open Real MeasureTheory Set Filter Topology

namespace DBN

/-! ### The kernel `g` in the `ψ` vocabulary -/

/-- Module C's kernel in its defining closed form (definitional). -/
lemma g_eq_thetaMoment (u : ℝ) : g u = Real.exp u * (thetaMoment 0 u - 1) / 2 := rfl

/-- `g(u) = e^{u} ψ(e^{4u})` (module A's `ψ`, module C's `g`). -/
lemma g_eq_exp_mul_psi (u : ℝ) : g u = Real.exp u * psi (Real.exp (4 * u)) := by
  rw [g_eq_thetaMoment, psi_exp_eq_thetaMoment]
  ring

/-! ### The substitution `x = e^{4u}` -/

/-- `u ↦ e^{4u}` maps `(0, ∞)` onto `(1, ∞)`. -/
lemma image_exp_four_mul_Ioi : (fun u : ℝ ↦ Real.exp (4 * u)) '' Ioi 0 = Ioi 1 := by
  ext x
  constructor
  · rintro ⟨u, hu, rfl⟩
    have hu' : (0 : ℝ) < u := hu
    exact Real.one_lt_exp_iff.mpr (by linarith)
  · intro hx
    have hx' : (1 : ℝ) < x := hx
    refine ⟨Real.log x / 4, div_pos (Real.log_pos hx') (by norm_num : (0:ℝ) < 4), ?_⟩
    show Real.exp (4 * (Real.log x / 4)) = x
    rw [mul_div_cancel₀ _ (by norm_num : (4 : ℝ) ≠ 0), Real.exp_log (zero_lt_one.trans hx')]

/-- `d/du e^{4u} = 4 e^{4u}`. -/
lemma hasDerivAt_exp_four_mul (u : ℝ) :
    HasDerivAt (fun v : ℝ ↦ Real.exp (4 * v)) (4 * Real.exp (4 * u)) u := by
  have h : HasDerivAt (fun v : ℝ ↦ Real.exp (4 * v)) (Real.exp (4 * u) * 4) u := by
    simpa using ((hasDerivAt_id u).const_mul (4 : ℝ)).exp
  exact h.congr_deriv (mul_comm _ _)

/-- **Change of variables `x = e^{4u}`** on `(1, ∞)`, for ANY `G` (both sides are Bochner
integrals, so no integrability hypothesis is needed: the Jacobian formula is an identity of
integrals, integrable or not). -/
theorem integral_Ioi_one_eq_integral_exp_four_mul {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (G : ℝ → E) :
    ∫ x in Ioi (1 : ℝ), G x
      = ∫ u in Ioi (0 : ℝ), (4 * Real.exp (4 * u)) • G (Real.exp (4 * u)) := by
  have hinj : InjOn (fun u : ℝ ↦ Real.exp (4 * u)) (Ioi 0) := fun a _ b _ hab ↦ by
    have h := Real.exp_injective hab
    linarith
  rw [← image_exp_four_mul_Ioi, integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi
    (fun u _ ↦ (hasDerivAt_exp_four_mul u).hasDerivWithinAt) hinj G]
  refine setIntegral_congr_fun measurableSet_Ioi (fun u _ ↦ ?_)
  rw [abs_of_pos (by positivity : (0 : ℝ) < 4 * Real.exp (4 * u))]

/-! ### Complex powers of `e^{r}` and the integrand identity -/

/-- For real `r` and complex `w`: `((e^{r} : ℝ) : ℂ)^w = exp(r w)`. -/
lemma ofReal_exp_cpow (r : ℝ) (w : ℂ) :
    ((Real.exp r : ℝ) : ℂ) ^ w = Complex.exp ((r : ℂ) * w) := by
  rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr (Real.exp_pos r).ne'),
    ← Complex.ofReal_log (Real.exp_pos r).le, Real.log_exp]

/-- **The integrand identity** at `x = e^{4u}`, `s = 1/2 + iz/2`:
`4 e^{4u} ψ(x) (x^{s/2−1} + x^{(1−s)/2−1}) = 8 g(u) cos(zu)`. -/
theorem xiCos_integrand (z : ℂ) (u : ℝ) :
    (4 * Real.exp (4 * u)) • ((psi (Real.exp (4 * u)) : ℂ) *
      (((Real.exp (4 * u) : ℝ) : ℂ) ^ ((1 / 2 + Complex.I * z / 2) / 2 - 1)
        + ((Real.exp (4 * u) : ℝ) : ℂ) ^ ((1 - (1 / 2 + Complex.I * z / 2)) / 2 - 1)))
      = 8 * (((g u : ℝ) : ℂ) * Complex.cos (z * u)) := by
  rw [Complex.real_smul, ofReal_exp_cpow, ofReal_exp_cpow, g_eq_exp_mul_psi]
  have e1 : Complex.exp (4 * (u : ℂ))
        * Complex.exp (4 * (u : ℂ) * ((1 / 2 + Complex.I * z / 2) / 2 - 1))
      = Complex.exp (u : ℂ) * Complex.exp (z * u * Complex.I) := by
    rw [← Complex.exp_add, ← Complex.exp_add]
    congr 1
    ring
  have e2 : Complex.exp (4 * (u : ℂ))
        * Complex.exp (4 * (u : ℂ) * ((1 - (1 / 2 + Complex.I * z / 2)) / 2 - 1))
      = Complex.exp (u : ℂ) * Complex.exp (-(z * u) * Complex.I) := by
    rw [← Complex.exp_add, ← Complex.exp_add]
    congr 1
    ring
  have hcos := Complex.two_cos (z * u)
  push_cast
  linear_combination (4 * (psi (Real.exp (4 * u)) : ℂ)) * e1
    + (4 * (psi (Real.exp (4 * u)) : ℂ)) * e2
    - (4 * (psi (Real.exp (4 * u)) : ℂ) * Complex.exp (u : ℂ)) * hcos

/-! ### Riemann's integral as a cosine transform -/

/-- **Module B** (design memo section 5, row B): for EVERY `z ∈ ℂ`,
`completedRiemannZeta₀ (1/2 + iz/2) = 8 ∫_0^∞ g(u) cos(zu) du`, with `g(u) = e^{u} ψ(e^{4u})`.
A classical identity; nothing here concerns the zeros of `ζ`.  conjecture1_proved = False. -/
theorem completedRiemannZeta₀_half_add_eq (z : ℂ) :
    completedRiemannZeta₀ (1 / 2 + Complex.I * z / 2)
      = 8 * ∫ u in Ioi (0 : ℝ), ((g u : ℝ) : ℂ) * Complex.cos (z * u) := by
  rw [completedRiemannZeta₀_eq_integral_psi, integral_Ioi_one_eq_integral_exp_four_mul,
    ← integral_const_mul]
  exact setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ xiCos_integrand z u

end DBN
end -- Solutions.DBNPort.DBNXiCos

section -- Solutions.DBNPort.DBNXiIBP
/-
Provenance: ported from DrMurphyIsIn/qrh-debruijn-newman
(https://github.com/DrMurphyIsIn/qrh-debruijn-newman),
commit b96cb435c739ef83a541b92e5f9cb53793bb0db7, file lean/dbn/DBNXiIBP.lean,
which copies it byte-identically from DrMurphyIsIn/Arda (https://github.com/DrMurphyIsIn/Arda),
commit 9d224adfad0b78708dbcc4ab67d451e4b4bda859, file telperion/examples/dbn/lean/DBNXiIBP.lean.
Author: Peter W. Murphy.
Licensed under the Apache License, Version 2.0 (https://www.apache.org/licenses/LICENSE-2.0);
see LICENSE and NOTICE in this repository.

Modified in this repository (Apache-2.0, section 4(b)): import path renamed; build options added.
No statement of a kept declaration was changed. The original header below is kept verbatim; it may
mention declarations or files that this port does not include.
-/
/-
  DBNXiIBP -- Route C / C2, module D of the design memo
  telperion/docs/DESIGN_RH_dbn_H0_eq_xi_2026-09-22.md (section 2 step (4), section 5 row D).

  Two integrations by parts on `(0, ∞)` against `cos(zu)`, for EVERY complex `z`:

    (z² + 1) ∫_0^∞ g(u) cos(zu) du = −g'(0) − ∫_0^∞ (g'' − g)(u) cos(zu) du,

  and, combined with module C's `g'(0) = −1/2` and `∫_0^∞ (g'' − g) cos(zu) du = 8 H_0(z)`,

    (z² + 1) ∫_0^∞ g(u) cos(zu) du = 1/2 − 8 H_0(z).

  Each integration by parts is one application of Mathlib's `integral_Ioi_mul_deriv_eq_deriv_mul`
  (a Bochner-integral statement on `Ioi 0` with values in `ℂ`):
    * IBP-1: `u = g`, `v = −z sin(z·)`, `v' = −z² cos(z·)`; the boundary term vanishes at `0⁺`
      (`sin 0 = 0`) and at `+∞` (super-exponential decay of `g` against `e^{‖z‖u}`);
    * IBP-2: `u = g'`, `v = cos(z·)`, `v' = −z sin(z·)`; the boundary term is `g'(0)` at `0⁺`
      and `0` at `+∞`.
  Every hypothesis (the two `HasDerivAt` families, the four `IntegrableOn` side conditions, the
  four boundary limits) is a lemma of module C (DBNGKernel.lean), stated there in exactly the
  `Pi.mul` shape this lemma consumes; no `tsum` is interchanged with an integral anywhere.

  What IS proved here (axiom-clean, see AxiomGuardDBN.lean): `integral_g_cos_ibp` and
  `integral_g_cos_eq` above.

  SCOPE.  One input to the representation theorem H_0 = ξ/8 (registry node RH.dbn_H0_eq_xi,
  assembled in DBNXi.lean), which is an identity between two entire functions and is not
  RH-equivalent.  Nothing here says anything about where the zeros of H_t lie.  Nothing here
  proves RH.  conjecture1_proved = False.
-/

set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000

open Real MeasureTheory Set Filter Topology

namespace DBN

/-- **Module D** (design memo section 5, row D): the double integration by parts
`(z² + 1) ∫_0^∞ g cos(z·) = −g'(0) − ∫_0^∞ (g'' − g) cos(z·)`, for every complex `z`. -/
theorem integral_g_cos_ibp (z : ℂ) :
    (z ^ 2 + 1) * ∫ u in Ioi (0 : ℝ), ((g u : ℝ) : ℂ) * Complex.cos (z * u)
      = -((g' 0 : ℝ) : ℂ) - ∫ u in Ioi (0 : ℝ), ((g'' u - g u : ℝ) : ℂ) * Complex.cos (z * u) := by
  -- IBP-1: `u = g`, `v = −sin(z·)·z`
  have I1 : ∫ x in Ioi (0 : ℝ), ((g x : ℝ) : ℂ) * (-(Complex.cos (z * x) * z) * z)
      = 0 - 0 - ∫ x in Ioi (0 : ℝ), ((g' x : ℝ) : ℂ) * (-Complex.sin (z * x) * z) :=
    integral_Ioi_mul_deriv_eq_deriv_mul
      (u := fun u ↦ ((g u : ℝ) : ℂ)) (u' := fun u ↦ ((g' u : ℝ) : ℂ))
      (v := fun x : ℝ ↦ -Complex.sin (z * x) * z)
      (v' := fun x : ℝ ↦ -(Complex.cos (z * x) * z) * z)
      (fun x _ ↦ hasDerivAt_ofReal_g x) (fun x _ ↦ hasDerivAt_neg_sin_mul_ofReal_mul z x)
      (integrableOn_ofReal_g_mul_cos_deriv2 z) (integrableOn_ofReal_g'_mul_cos_deriv z)
      (tendsto_ofReal_g_mul_cos_deriv_nhdsGT z) (tendsto_ofReal_g_mul_cos_deriv_atTop z)
  -- IBP-2: `u = g'`, `v = cos(z·)`
  have I2 : ∫ x in Ioi (0 : ℝ), ((g' x : ℝ) : ℂ) * (-Complex.sin (z * x) * z)
      = 0 - ((g' 0 : ℝ) : ℂ) - ∫ x in Ioi (0 : ℝ), ((g'' x : ℝ) : ℂ) * Complex.cos (z * x) :=
    integral_Ioi_mul_deriv_eq_deriv_mul
      (u := fun u ↦ ((g' u : ℝ) : ℂ)) (u' := fun u ↦ ((g'' u : ℝ) : ℂ))
      (v := fun x : ℝ ↦ Complex.cos (z * x)) (v' := fun x : ℝ ↦ -Complex.sin (z * x) * z)
      (fun x _ ↦ hasDerivAt_ofReal_g' x) (fun x _ ↦ hasDerivAt_cos_mul_ofReal z x)
      (integrableOn_ofReal_g'_mul_cos_deriv z) (integrableOn_ofReal_g''_mul_cos_pi z)
      (tendsto_ofReal_g'_mul_cos_nhdsGT z) (tendsto_ofReal_g'_mul_cos_atTop z)
  have hL : ∫ x in Ioi (0 : ℝ), ((g x : ℝ) : ℂ) * (-(Complex.cos (z * x) * z) * z)
      = -z ^ 2 * ∫ u in Ioi (0 : ℝ), ((g u : ℝ) : ℂ) * Complex.cos (z * u) := by
    rw [← integral_const_mul]
    congr 1
    funext x
    ring
  have hsub : ∫ u in Ioi (0 : ℝ), ((g'' u - g u : ℝ) : ℂ) * Complex.cos (z * u)
      = (∫ u in Ioi (0 : ℝ), ((g'' u : ℝ) : ℂ) * Complex.cos (z * u))
        - ∫ u in Ioi (0 : ℝ), ((g u : ℝ) : ℂ) * Complex.cos (z * u) := by
    rw [← integral_sub (integrableOn_g''_mul_cos z) (integrableOn_g_mul_cos z)]
    congr 1
    funext u
    push_cast
    ring
  rw [hL] at I1
  rw [hsub]
  linear_combination -I1 + I2

/-- The E-ready form of module D: `(z² + 1) ∫_0^∞ g(u) cos(zu) du = 1/2 − 8 H_0(z)` for every
complex `z` (module C supplies `g'(0) = −1/2` and `∫_0^∞ (g'' − g) cos(z·) = 8 H_0(z)`). -/
theorem integral_g_cos_eq (z : ℂ) :
    (z ^ 2 + 1) * ∫ u in Ioi (0 : ℝ), ((g u : ℝ) : ℂ) * Complex.cos (z * u)
      = 1 / 2 - 8 * H 0 z := by
  rw [integral_g_cos_ibp, integral_g''_sub_g_mul_cos, g'_zero]
  push_cast
  ring

end DBN
end -- Solutions.DBNPort.DBNXiIBP

section -- Solutions.DBNPort.DBNXi
/-
Provenance: ported from DrMurphyIsIn/qrh-debruijn-newman
(https://github.com/DrMurphyIsIn/qrh-debruijn-newman),
commit b96cb435c739ef83a541b92e5f9cb53793bb0db7, file lean/dbn/DBNXi.lean,
which copies it byte-identically from DrMurphyIsIn/Arda (https://github.com/DrMurphyIsIn/Arda),
commit 9d224adfad0b78708dbcc4ab67d451e4b4bda859, file telperion/examples/dbn/lean/DBNXi.lean.
Author: Peter W. Murphy.
Licensed under the Apache License, Version 2.0 (https://www.apache.org/licenses/LICENSE-2.0);
see LICENSE and NOTICE in this repository.

Modified in this repository (Apache-2.0, section 4(b)): import paths renamed; build options added;
unused `H_zero_I` removed.
No statement of a kept declaration was changed. The original header below is kept verbatim; it may
mention declarations or files that this port does not include.
-/
/-
  DBNXi -- Route C / C2, module E of the design memo
  telperion/docs/DESIGN_RH_dbn_H0_eq_xi_2026-09-22.md (section 2 "Assembly", section 5 row E).

  The representation theorem (registry node RH.dbn_H0_eq_xi, statement verbatim):

    H_0(z) = (1/8) ξ(1/2 + iz/2)        for EVERY z ∈ ℂ,

  with `H_0 = DBN.H 0` the island's `∫_0^∞ Φ(u) cos(zu) du` and `ξ = LiCriterion.riemannXi`, the
  pinned upstream ENTIRE xi `(1/2) s (s − 1) Λ₀(s) + 1/2` built on Mathlib's
  `completedRiemannZeta₀` (so no `s ≠ 0, 1` side condition appears anywhere).

  Assembly (pure algebra on the three inputs):
    * module B (DBNXiCos): `Λ₀(1/2 + iz/2) = 8 J(z)`, `J(z) := ∫_0^∞ g(u) cos(zu) du`,
    * modules C + D (DBNGKernel, DBNXiIBP): `(z² + 1) J(z) = 1/2 − 8 H_0(z)`,
    * at `s = 1/2 + iz/2`: `s (s − 1) = −(z² + 1)/4`, so
      `ξ(s) = (1/2)(−(z² + 1)/4)(8 J) + 1/2 = −(z² + 1) J + 1/2 = 8 H_0(z)`.
  Module A (DBNXiRiemann) enters through B.

  What IS proved here (axiom-clean, see AxiomGuardDBN.lean):
    * `dbn_H0_eq_xi` -- the registry statement of RH.dbn_H0_eq_xi, verbatim, unconditional;
    * `DBN.H_zero_I : H 0 I = 1/16` -- the sanity corollary at `z = i` (`1/2 + i·i/2 = 0` and
      `ξ(0) = 1/2`), i.e. `∫_0^∞ Φ(u) cosh(u) du = 1/16`.

  SCOPE.  This is an identity between two entire functions (Riemann 1859; Titchmarsh, The Theory
  of the Riemann Zeta-Function, 2nd ed., section 10.1; Polymath15 arXiv:1904.12438 eq. (3)).  It
  is NOT RH-equivalent and says nothing about where the zeros of ξ, H_0 or H_t lie, nothing about
  the de Bruijn-Newman constant (not defined on this island), and nothing about de Bruijn's
  t ≥ 1/2 theorem (registry node RH.dbn_debruijn_real_zeros, a separate node, not proved here).
  Nothing here proves RH.  conjecture1_proved = False.
-/

set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000

open MeasureTheory Set

/-- **The C2 representation theorem** (registry node RH.dbn_H0_eq_xi, statement verbatim):
`H_0(z) = (1/8) ξ(1/2 + iz/2)` for every complex `z`, with `ξ = LiCriterion.riemannXi` the entire
xi.  An identity between two entire functions; NOT RH-equivalent, and nothing here concerns the
location of any zero.  Nothing here proves RH.  conjecture1_proved = False. -/
theorem dbn_H0_eq_xi (z : ℂ) :
    DBN.H 0 z = (1 / 8 : ℂ) * LiCriterion.riemannXi (1 / 2 + Complex.I * z / 2) := by
  set J : ℂ := ∫ u in Ioi (0 : ℝ), ((DBN.g u : ℝ) : ℂ) * Complex.cos (z * u)
  have hB : completedRiemannZeta₀ (1 / 2 + Complex.I * z / 2) = 8 * J :=
    DBN.completedRiemannZeta₀_half_add_eq z
  have hD : (z ^ 2 + 1) * J = 1 / 2 - 8 * DBN.H 0 z := DBN.integral_g_cos_eq z
  unfold LiCriterion.riemannXi
  rw [hB]
  linear_combination (1 / 8 : ℂ) * hD - (J * z ^ 2 / 8) * Complex.I_sq

namespace DBN


end DBN
end -- Solutions.DBNPort.DBNXi

section -- Solutions.DBNPort.DBNRealZerosIff
/-
Provenance: ported from DrMurphyIsIn/qrh-debruijn-newman
(https://github.com/DrMurphyIsIn/qrh-debruijn-newman),
commit b96cb435c739ef83a541b92e5f9cb53793bb0db7, file lean/dbn/DBNRealZerosIff.lean,
which copies it byte-identically from DrMurphyIsIn/Arda (https://github.com/DrMurphyIsIn/Arda),
commit 9d224adfad0b78708dbcc4ab67d451e4b4bda859, file telperion/examples/dbn/lean/DBNRealZerosIff.lean.
Author: Peter W. Murphy.
Licensed under the Apache License, Version 2.0 (https://www.apache.org/licenses/LICENSE-2.0);
see LICENSE and NOTICE in this repository.

Modified in this repository (Apache-2.0, section 4(b)): import path renamed; build options added;
six unused declarations removed (`H0EqXi`, `xiArg_re_eq_half_iff`, `xiArg_surj`, `xiArgInv_im`,
`dbn_rh_iff_H0_real_zeros_of_H0_eq_xi`, `dbn_rh_iff_H0_real_zeros_of_obligation`).
No statement of a kept declaration was changed. The original header below is kept verbatim; it may
mention declarations or files that this port does not include.
-/
/-
  DBNRealZerosIff -- Route C / C4 bridge on the de Bruijn-Newman island
  (telperion/docs/RH_ROUTES_ROADMAP_2026-09-16.md section 4, registry node
  RH.dbn_rh_iff_H0_real_zeros).

  The classical equivalence (de Bruijn 1950; Polymath15 arXiv:1904.12438 eq. (3); Titchmarsh 10.1)

    RH  <->  every zero of H_0 is real,

  with RH written in the registry's AND-ladder strip grammar
  (forall rho, zeta rho = 0 -> 0 < Re rho -> Re rho < 1 -> Re rho = 1/2), is proved here
  CONDITIONALLY on the C2 representation theorem

    H_0(z) = (1/8) xi(1/2 + i z/2)        (registry node RH.dbn_H0_eq_xi),

  which is NOT proved in THIS module.  (It is proved on the island as `dbn_H0_eq_xi` in DBNXi.lean,
  modules A-E of DESIGN_RH_dbn_H0_eq_xi_2026-09-22.md; this module does not import it.)  C2 enters
  every conditional statement below as an explicit hypothesis `hC2`, and is also packaged once as
  the named Prop obligation `DBN.H0EqXi` so the input has one canonical name.

  What IS proved here, axiom-clean (AxiomGuardDBN.lean):
    * the C4 change of variables z |-> 1/2 + i z/2: its real part, the fact that it carries
      the real axis EXACTLY onto the critical line, its explicit inverse s |-> -2 i (s - 1/2),
      and the imaginary part of that inverse (xiArg_re, xiArg_re_eq_half_iff, xiArg_surj,
      xiArgInv_im -- re-derived here; a sibling branch has the same four lemmas unmerged),
    * xi(s) = 0 <-> (zeta s = 0 and 0 < Re s < 1), unpacked from the pinned upstream
      LiCriterion.xi_zeros_are_nontrivial_zeros (discharged upstream via Lc/XiZeros, no axiom),
    * GIVEN C2: H_0 z = 0 <-> xi(1/2 + i z/2) = 0 (the factor 1/8 is a nonzero constant),
    * GIVEN C2: dbn_rh_iff_H0_real_zeros_of_H0_eq_xi, whose conclusion is the registry
      statement of RH.dbn_rh_iff_H0_real_zeros verbatim.

  The registry theorem `dbn_rh_iff_H0_real_zeros` itself is deliberately NOT stated in this
  module: its registry statement is unconditional.  It is stated in DBNRealZerosIffFinal.lean as
  the one-line specialisation `dbn_rh_iff_H0_real_zeros_of_H0_eq_xi dbn_H0_eq_xi`.

  SCOPE.  The equivalence is a BRIDGE between two grammars of the same open conjecture: proving
  it proves NOTHING about RH in either direction, bounds nothing about the de Bruijn-Newman
  constant, and does not prove C2.  Nothing here proves RH.  conjecture1_proved = False.
-/

set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000

namespace DBN


/-! ### The C4 change of variables `z ↦ 1/2 + i z/2` (unconditional) -/

/-- Real part of the C4 reindexing `z ↦ 1/2 + i z/2`. -/
theorem xiArg_re (z : ℂ) : (1 / 2 + Complex.I * z / 2).re = 1 / 2 - z.im / 2 := by
  simp only [Complex.add_re, Complex.div_ofNat_re, Complex.I_mul_re, Complex.one_re]
  ring


/-! ### Zeros of xi are exactly the strip zeros of zeta (upstream, unpacked) -/

/-- `LiCriterion.xi_zeros_are_nontrivial_zeros` with the subtype `NontrivialZero` unpacked into
the AND-ladder strip grammar used by the registry statement. -/
theorem riemannXi_eq_zero_iff_strip_zero (s : ℂ) :
    LiCriterion.riemannXi s = 0 ↔ riemannZeta s = 0 ∧ 0 < s.re ∧ s.re < 1 := by
  rw [LiCriterion.xi_zeros_are_nontrivial_zeros s]
  constructor
  · rintro ⟨ρ, rfl⟩
    exact ρ.property
  · intro h
    exact ⟨⟨s, h⟩, rfl⟩

/-! ### The conditional bridge -/

/-- GIVEN C2: `H_0 z = 0 ↔ xi(1/2 + i z/2) = 0`, because `1/8 ≠ 0`. -/
theorem H_zero_eq_zero_iff_of_H0_eq_xi
    (hC2 : ∀ z : ℂ, DBN.H 0 z = (1 / 8 : ℂ) * LiCriterion.riemannXi (1 / 2 + Complex.I * z / 2))
    (z : ℂ) :
    DBN.H 0 z = 0 ↔ LiCriterion.riemannXi (1 / 2 + Complex.I * z / 2) = 0 := by
  rw [hC2 z]
  constructor
  · intro h
    rcases mul_eq_zero.mp h with h8 | hxi
    · norm_num at h8
    · exact hxi
  · intro h
    rw [h, mul_zero]

end DBN

end -- Solutions.DBNPort.DBNRealZerosIff

section -- Solutions.DBNPort.DBNZeroFreeHalfplane
/-
Provenance: ported from DrMurphyIsIn/qrh-debruijn-newman
(https://github.com/DrMurphyIsIn/qrh-debruijn-newman),
commit b96cb435c739ef83a541b92e5f9cb53793bb0db7, file lean/dbn/DBNZeroFreeHalfplane.lean,
which copies it byte-identically from DrMurphyIsIn/Arda (https://github.com/DrMurphyIsIn/Arda),
commit 9d224adfad0b78708dbcc4ab67d451e4b4bda859, file telperion/examples/dbn/lean/DBNZeroFreeHalfplane.lean.
Author: Peter W. Murphy.
Licensed under the Apache License, Version 2.0 (https://www.apache.org/licenses/LICENSE-2.0);
see LICENSE and NOTICE in this repository.

Modified in this repository (Apache-2.0, section 4(b)): imports renamed, with `DBNXi` and
`DBNRealZerosIff` in place of `DBNRealZerosIffFinal` (not ported); build options added; the 7/8
instances `dbn_real_zeros_of_qrh` and `dbn_H0_im_sq_le_of_qrh` removed.
No statement of a kept declaration was changed. The original header below is kept verbatim; it may
mention declarations or files that this port does not include.
-/
/-
  DBNZeroFreeHalfplane -- Route C: a zero-free half-plane for zeta bounds the de Bruijn-Newman
  real-zero time.  CONDITIONAL corollary of the parametric de Bruijn theorem
  (`dbn_debruijn_parametric`, DBNM1Parametric) and the representation theorem
  `dbn_H0_eq_xi` (DBNXi).

    `dbn_real_zeros_of_zeta_halfplane`: for every real `θ`, if `ζ(s) ≠ 0` whenever `θ < Re s`,
        then for every `t ≥ (2θ − 1)²/2 = 2(θ − 1/2)²` every zero of `H_t` is real.
    `dbn_real_zeros_of_qrh`: the instance `θ = 7/8`, threshold `t ≥ 9/32`, with the hypothesis
        stated EXACTLY as OpenAI's quasi-Riemann-hypothesis theorem
        `OAI.riemannZeta_ne_zero_of_seven_eighths_lt_re` (github.com/openai/math, lean/, family
        003, Apache-2.0), closed over its implicit binder:
        `∀ s : ℂ, (7 / 8 : ℝ) < s.re → riemannZeta s ≠ 0`.

  Coordinates.  `H_0(z) = ξ(1/2 + iz/2)/8` (`dbn_H0_eq_xi`), so a zero `z` of `H_0` gives a strip
  zero `s = 1/2 + iz/2` of ζ (`riemannXi_eq_zero_iff_strip_zero`) with `Re s = 1/2 − Im z/2`
  (`xiArg_re`).  The half-plane hypothesis gives `Re s ≤ θ`, i.e. `−Im z ≤ 2θ − 1`; evenness
  `H_neg` gives the other side.  So `(Im z)² ≤ (2θ − 1)²`, and `m1_H_real_zeros_of_im_sq_le`
  (heat-flow contraction + Hurwitz) closes the strip at `t = (2θ − 1)²/2`.

  No side condition on `θ` is needed: for `θ < 1/2` the two one-sided bounds are contradictory,
  so `H_0` has no zeros and the conclusion holds for the stated `t`.  (By Hardy, ζ has zeros on
  `Re s = 1/2`, so the hypothesis is false for `θ < 1/2`; that is not used.)

  SCOPE.  The hypothesis is a zero-free HALF-PLANE, not RH: RH is the case `θ = 1/2` (threshold
  `t ≥ 0`, i.e. `Λ ≤ 0`).  The island does not define the de Bruijn-Newman constant (sInf trap,
  see DBNDefs), so "Λ ≤ 9/32" is stated here sInf-free: every zero of `H_t` is real for every
  `t ≥ 9/32`.  This module does NOT prove the 7/8 half-plane; it carries it as an explicit
  hypothesis.  A discharge lives on a separate island pinned to OpenAI's toolchain
  (telperion/examples/oai_qrh_bridge, theorem `qrh_seven_eighths`); the two islands use different
  Mathlib pins, and the cross-pin identity of `riemannZeta` is documented in
  telperion/docs/QRH_DBN_BRIDGE_2026-10-07.md, not kernel-checked across pins.
  Nothing here proves RH.  conjecture1_proved = False.
-/

set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000

namespace DBN

/-- One-sided bound: if ζ has no zero with `θ < Re s`, every zero `w` of `H_0` has
`−Im w ≤ 2θ − 1`. -/
theorem H0_neg_im_le_of_zeta_halfplane {θ : ℝ}
    (hfree : ∀ s : ℂ, θ < s.re → riemannZeta s ≠ 0) {w : ℂ} (hw : H 0 w = 0) :
    -w.im ≤ 2 * θ - 1 := by
  obtain ⟨hζ, -, -⟩ := (riemannXi_eq_zero_iff_strip_zero _).mp
    ((H_zero_eq_zero_iff_of_H0_eq_xi dbn_H0_eq_xi w).mp hw)
  have h : (1 / 2 + Complex.I * w / 2).re ≤ θ := not_lt.mp fun h ↦ hfree _ h hζ
  rw [xiArg_re] at h
  linarith

/-- A zero-free half-plane `θ < Re s` for ζ puts every zero of `H_0` in
`(Im z)² ≤ (2θ − 1)²`.  Not RH unless `θ = 1/2`. -/
theorem H0_im_sq_le_of_zeta_halfplane {θ : ℝ}
    (hfree : ∀ s : ℂ, θ < s.re → riemannZeta s ≠ 0) {z : ℂ} (hz : H 0 z = 0) :
    z.im ^ 2 ≤ (2 * θ - 1) ^ 2 := by
  have h1 := H0_neg_im_le_of_zeta_halfplane hfree hz
  have h2 := H0_neg_im_le_of_zeta_halfplane hfree (w := -z) (by rw [H_neg]; exact hz)
  rw [Complex.neg_im, neg_neg] at h2
  nlinarith

end DBN

/-- **Zero-free half-plane ⇒ real zeros of `H_t`** (de Bruijn 1950 Thm 13 with the strip read off
a zero-free half-plane).  For every real `θ`: if `ζ(s) ≠ 0` whenever `θ < Re s`, then every zero
of `H_t` is real for every `t ≥ 2(θ − 1/2)²`.  Classically `Λ ≤ 2(θ − 1/2)²`; the island does not
define `Λ`.  The hypothesis is the caller's; a zero-free half-plane is NOT RH (RH is `θ = 1/2`).
Nothing here proves RH.  conjecture1_proved = False. -/
theorem solution (θ : ℝ)
    (hfree : ∀ s : ℂ, θ < s.re → riemannZeta s ≠ 0) :
    ∀ t : ℝ, 2 * (θ - 1 / 2) ^ 2 ≤ t → ∀ z : ℂ, DBN.H t z = 0 → z.im = 0 := by
  intro t ht z hz
  have h0 : 0 ≤ t := le_trans (by positivity) ht
  exact DBN.m1_H_real_zeros_of_im_sq_le (t0 := 0) (Y := (2 * θ - 1) ^ 2)
    (fun _ hw ↦ DBN.H0_im_sq_le_of_zeta_halfplane hfree hw) h0 (by nlinarith) hz

end -- Solutions.DBNPort.DBNZeroFreeHalfplane
