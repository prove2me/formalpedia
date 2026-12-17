-- Prove2me | solution 1 for Young.Hybrid.norm_kappa_le
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-17T17:07:40.345676+00:00
-- url     : https://prove2.me/submissions/d50ca85c-02af-48bd-a909-ad38f646869f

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
import Theorems.hex_30.hex_e3.Thm_Young_Hybrid_div_totient_le_rpow
import Theorems.hex_9f.hex_b3.Thm_Young_Hybrid_norm_nuFac_le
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

open scoped Classical in
/-- `|κ_r(c)| ≪ Q^ε Y^{2ε}` on the line `Re s = ε`. -/
theorem solution {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (Q Y : ℝ) (k r : ℕ) (y : ℝ) (c : ℕ), 0 < Q → 0 ≤ Y →
      ‖kappa Q Y ε k r y c‖ ≤ K * Q ^ ε * Y ^ (2 * ε) := by
  obtain ⟨K₁, hK₁, h₁⟩ := div_totient_le_rpow hε hε1
  obtain ⟨K₂, hK₂, h₂⟩ := norm_nuFac_le hε
  refine ⟨K₁ * K₂, by positivity, fun Q Y k r y c hQ hY ↦ ?_⟩
  by_cases hc : c = 0
  · subst hc; simp [kappa]; positivity
  by_cases hr : r = 0
  · subst hr
    have hs : ((ε : ℂ) + y * Complex.I) ≠ 0 := fun h ↦ by
      have := congrArg Complex.re h; simp at this; linarith
    simp [kappa, Complex.zero_cpow hs]; positivity
  by_cases hk : ((c * r : ℕ) : ℝ) ≤ Y ∧ Nat.Coprime c k
  swap
  · rw [show kappa Q Y ε k r y c = 0 from if_neg hk, norm_zero]; positivity
  unfold kappa
  rw [if_pos hk, norm_mul, norm_mul]
  have hc1 : (1 : ℝ) ≤ c := by exact_mod_cast Nat.one_le_iff_ne_zero.2 hc
  have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast Nat.one_le_iff_ne_zero.2 hr
  have hcY : (c : ℝ) ≤ Y := by
    have := hk.1; push_cast at this; nlinarith
  have hX : 0 < Q / (r * c) := by positivity
  have hXQ : Q / (r * c) ≤ Q := div_le_self hQ.le (by nlinarith)
  rw [Complex.norm_cpow_eq_rpow_re_of_pos hX]
  have hre : ((ε : ℂ) + y * Complex.I).re = ε := by simp
  rw [hre]
  have e1 : ‖(c : ℂ) / (c.totient : ℂ)‖ = (c : ℝ) / (c.totient : ℝ) := by
    rw [norm_div, Complex.norm_natCast, Complex.norm_natCast]
  rw [e1]
  have a1 := h₁ c hc
  have a2 := h₂ c hc ((ε : ℂ) + y * Complex.I) hre.ge
  have a3 : (Q / (r * c)) ^ ε ≤ Q ^ ε := Real.rpow_le_rpow hX.le hXQ hε.le
  have a4 : (c : ℝ) ^ ε ≤ Y ^ ε := Real.rpow_le_rpow (by linarith) hcY hε.le
  have hY2 : Y ^ (2 * ε) = Y ^ ε * Y ^ ε := by
    rw [two_mul, Real.rpow_add' hY (by linarith)]
  rw [hY2]
  have b1 : (c : ℝ) / (c.totient : ℝ) ≤ K₁ * Y ^ ε :=
    a1.trans (mul_le_mul_of_nonneg_left a4 (by linarith))
  have b2 : ‖nuFac c ((ε : ℂ) + y * Complex.I)‖ ≤ K₂ * Y ^ ε :=
    a2.trans (mul_le_mul_of_nonneg_left a4 hK₂.le)
  calc (c : ℝ) / (c.totient : ℝ) * ((Q / (r * c)) ^ ε * ‖nuFac c ((ε : ℂ) + y * Complex.I)‖)
      ≤ (K₁ * Y ^ ε) * (Q ^ ε * (K₂ * Y ^ ε)) := by gcongr
    _ = K₁ * K₂ * Q ^ ε * (Y ^ ε * Y ^ ε) := by ring
