-- Prove2me | solution 1 for Young.Hybrid.moduliSum_eq
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-17T17:27:16.764518+00:00
-- url     : https://prove2.me/submissions/e167caa3-c0d2-4e14-afcc-642e524356c8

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
import Definitions.hex_5e.hex_7c.Def_Young_Hybrid_Prop53Regroup
import Definitions.hex_0d.hex_34.Def_Young_Hybrid_Reduction
import Definitions.hex_ff.hex_34.Def_Young_Hybrid_SInfty
import Definitions.hex_f1.hex_dd.Def_Young_Hybrid_SmoothWeight
import Definitions.hex_cb.hex_ee.Def_Young_Hybrid_Statement
import Definitions.hex_2a.hex_85.Def_Young_Hybrid_Trivial
import Definitions.hex_f6.hex_ea.Def_Young_Hybrid_ZSeries
import Theorems.hex_cc.hex_ab.Thm_Young_Hybrid_kCompl_coprime
import Theorems.hex_4c.hex_ea.Thm_Young_Hybrid_prime_dvd_of_dvd_kPart
import Theorems.hex_73.hex_7c.Thm_Young_Hybrid_sum_moduli_eq_shift
import Mathlib

/-!
# `S_{≤Y}` regrouped by `(q'*, r_k)` (blueprint, Prop. 5.3)

`sum_small_regroup`: in the expansion of `S_{≤Y}`, collect the moduli `q` with `r_k(q) = r` and
`q'* ∣ q'`. The `q`-dependence of each term is `w(q/Q) q'/φ(q') 1[(q', x₁x₂y₁y₂) = 1]`, so the
`q`-sum is `moduliSum`, which `sum_moduli_eq_shift` evaluates. What is left is
`r k · 1[orth mod rk] α_x χ*(x₁)\bar χ*(x₂) \bar{α_y χ*(y₁)\bar χ*(y₂)}`.
-/

open Finset
open scoped ComplexConjugate

namespace Young.Hybrid





















/-- `moduliSum` vanishes unless `r` is `k`-smooth and `(c, kg) = 1`. -/
theorem moduliSum_eq_zero (w : YWeight) (Q : ℝ) {k r c g : ℕ}
    (h : ¬ (Nat.Coprime c (k * g) ∧ ∀ p, p.Prime → p ∣ r → p ∣ k)) :
    moduliSum w Q k r c g = 0 := by
  classical
  refine sum_eq_zero fun q _ ↦ ?_
  rw [if_neg]
  rintro ⟨hr, hc, hg⟩
  apply h
  refine ⟨Nat.Coprime.mul_right ?_ ?_, fun p hp hpr ↦ ?_⟩
  · exact Nat.Coprime.coprime_dvd_left hc (kCompl_coprime q k)
  · exact Nat.Coprime.coprime_dvd_left hc hg
  · rw [← hr] at hpr; exact prime_dvd_of_dvd_kPart hp hpr



end Young.Hybrid



open Finset
open scoped ComplexConjugate
open Young
open Young.Hybrid

open scoped Classical in
/-- **Prop 5.3 for one `(r, c, g)`**: `moduliSum` is the residue term plus the integral on
`Re s = ε`, or zero. -/
theorem solution (w : YWeight) {Q ε : ℝ} (hQ : 0 < Q) (hε : 0 < ε) (hε1 : ε < 1)
    {k r c g : ℕ} (hk : k ≠ 0) (hg : g ≠ 0) (hr0 : r ≠ 0) (hc0 : c ≠ 0) :
    moduliSum w Q k r c g =
      if Nat.Coprime c (k * g) ∧ ∀ p, p.Prime → p ∣ r → p ∣ k then
        (c : ℂ) / (c.totient : ℂ) *
          (mellinW w 1 * ((Q / (r * c) : ℝ) : ℂ) * (eProd 1 * nuFac c 1 * deltaFac c (k * g) 1) +
            1 / (2 * Real.pi) * ∫ y : ℝ, mellinW w (ε + y * Complex.I) *
              ((Q / (r * c) : ℝ) : ℂ) ^ (ε + y * Complex.I) *
                zCont c (k * g) (ε + y * Complex.I))
      else 0 := by
  split_ifs with h
  · exact sum_moduli_eq_shift w hQ hε hε1 hk hg hr0 h.2 hc0 h.1
  · exact moduliSum_eq_zero w Q h
