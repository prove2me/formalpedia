-- Prove2me | solution 1 for Young.Hybrid.clog_add_one_le
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-17T16:44:17.722348+00:00
-- url     : https://prove2.me/submissions/28a93272-92fa-4b50-bfa3-f464be6291d4

/-
Copyright 2026 Rasmus Rahbek Østergaard and contributors. Licensed under the Apache License 2.0.
-/
import Definitions.hex_20.hex_86.Def_EH_LargeSieve
import Definitions.hex_d3.hex_d8.Def_Young_Hybrid_Bootstrap
import Definitions.hex_fd.hex_50.Def_Young_Hybrid_CharDetect
import Definitions.hex_f6.hex_9b.Def_Young_Hybrid_Characters
import Definitions.hex_39.hex_73.Def_Young_Hybrid_ConductorSplit
import Definitions.hex_24.hex_2e.Def_Young_Hybrid_Delta2
import Definitions.hex_35.hex_1b.Def_Young_Hybrid_DeltaSep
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
import Definitions.hex_fc.hex_57.Def_Young_Hybrid_Prop53Bound
import Definitions.hex_87.hex_f8.Def_Young_Hybrid_Prop53Chars
import Definitions.hex_b0.hex_f8.Def_Young_Hybrid_Prop53Expand
import Definitions.hex_5e.hex_7c.Def_Young_Hybrid_Prop53Regroup
import Definitions.hex_15.hex_24.Def_Young_Hybrid_Prop53Sep
import Definitions.hex_7e.hex_d8.Def_Young_Hybrid_Prop53Shift
import Definitions.hex_0d.hex_34.Def_Young_Hybrid_Reduction
import Definitions.hex_ff.hex_34.Def_Young_Hybrid_SInfty
import Definitions.hex_c9.hex_de.Def_Young_Hybrid_SmoothCount
import Definitions.hex_f1.hex_dd.Def_Young_Hybrid_SmoothWeight
import Definitions.hex_cb.hex_ee.Def_Young_Hybrid_Statement
import Definitions.hex_2a.hex_85.Def_Young_Hybrid_Trivial
import Definitions.hex_f6.hex_ea.Def_Young_Hybrid_ZSeries
import Mathlib

/-!
# Bounding the shifted integral `S'_{≤Y}` (blueprint, Prop. 5.3)

* `sum_allPrim_dyadic`: a sum over primitive characters of conductor `c ≤ M`, `(c, ℓ) = 1`,
  splits into the dyadic families `primFam (2^j) ℓ`, `j ≤ ⌈log₂ M⌉`.
* `norm_piece_le`: each `(r, S)`-piece of `H(y)` is bounded by `norm_family_le` and the
  `Δ`-bounds at `(2^j, rk, U, N)`.
* `norm_shiftH_le`: the pointwise bound for `H(y)`, uniform in `y`.
* `div_totient_le_rpow`, `norm_kappa_le`, `clog_add_one_le`, `sum_r_le`: the counting bounds
  (`n/φ(n) ≪ n^ε`, `|κ| ≪ Q^ε Y^{2ε}`, `log ≪ M^ε`, smooth `r` cost `(Yk)^{3ε}`).
* `norm_smallShift_le`: **the shifted integral is acceptable**,
  `|S'_{≤Y}| ≪ Q^ε Y^{2ε} (Yk)^{3ε} (kN)^{3ε} D ‖α‖²` when `Δ(2^j, rk, U, N) ≤ D` for all
  `k`-smooth `r ≤ Y`, `2^j ≤ 2Y/r` and `U ∈ {T/2, T, 2T}`. In the application `Y ≍ N/(QkT)` up
  to `(QkTN)^{O(ε)}`, so `R²ℓU ≤ 8Y²kT` is the `Δ'` constraint at `N/(kQT)` up to the window.
-/

open Finset MeasureTheory
open scoped ComplexConjugate

namespace Young.Hybrid































end Young.Hybrid



open Finset MeasureTheory
open scoped ComplexConjugate
open Young
open Young.Hybrid

/-- `⌈log₂ M⌉ + 1 ≪_ε M^ε`. -/
theorem solution {ε : ℝ} (hε : 0 < ε) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ M : ℕ, 1 ≤ M → ((Nat.clog 2 M + 1 : ℕ) : ℝ) ≤ K * (M : ℝ) ^ ε := by
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨2 + 1 / (ε * Real.log 2), by have : 0 ≤ 1 / (ε * Real.log 2) := by positivity
                                       linarith, fun M hM ↦ ?_⟩
  have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have hMe : 1 ≤ (M : ℝ) ^ ε := Real.one_le_rpow hM1 hε.le
  have hc : (Nat.clog 2 M : ℝ) ≤ 1 + (M : ℝ) ^ ε / (ε * Real.log 2) := by
    rcases Nat.eq_or_lt_of_le hM with h | h
    · subst h; simp; positivity
    · have h1 := Nat.pow_pred_clog_lt_self (b := 2) (by norm_num) h
      have h2 : ((2 ^ (Nat.clog 2 M).pred : ℕ) : ℝ) < M := by exact_mod_cast h1
      push_cast at h2
      have h3 : ((Nat.clog 2 M).pred : ℝ) * Real.log 2 < Real.log M := by
        rw [← Real.log_pow]; exact Real.log_lt_log (by positivity) h2
      have h4 := Real.log_le_rpow_div (Nat.cast_nonneg M) hε
      have h5 : (Nat.clog 2 M : ℝ) ≤ (Nat.clog 2 M).pred + 1 := by
        rw [Nat.pred_eq_sub_one]
        rcases Nat.eq_zero_or_pos (Nat.clog 2 M) with h0 | h0
        · rw [h0]; simp
        · rw [Nat.cast_sub h0]; simp
      have h6 : ((Nat.clog 2 M).pred : ℝ) ≤ (M : ℝ) ^ ε / (ε * Real.log 2) := by
        rw [le_div_iff₀ (by positivity)]
        have := h3.le.trans h4
        rw [le_div_iff₀ hε] at this
        nlinarith
      linarith
  push_cast
  have : (M : ℝ) ^ ε / (ε * Real.log 2) = 1 / (ε * Real.log 2) * (M : ℝ) ^ ε := by ring
  nlinarith
