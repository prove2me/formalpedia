-- Prove2me | solution 1 for Hadamard.polynomial_from_growth
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T13:28:06.181153+00:00
-- url     : https://prove2.me/submissions/ac23aff6-6de2-42b6-8ce4-f1896c336110

import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Analytic.Basic
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.InnerProductSpace.Harmonic.Basic
import Mathlib.Analysis.Calculus.ContDiff.RestrictScalars
import Mathlib.Analysis.InnerProductSpace.Laplacian
import Mathlib.MeasureTheory.Integral.CircleAverage
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.Complex.TaylorSeries
import Mathlib.Analysis.Analytic.Order
import Mathlib.Analysis.Normed.Module.MultipliableUniformlyOn
import Mathlib.Topology.Algebra.InfiniteSum.UniformOn
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Algebra.Polynomial.Degree.Defs
import Definitions.hex_31.hex_26.Def_FunctionsOfOneComplexVariable_EntireLog
import Definitions.hex_63.hex_d9.Def_FunctionsOfOneComplexVariable_BorelCaratheodory
import Definitions.hex_3f.hex_a7.Def_Hadamard_Basic
import Theorems.hex_d4.hex_5d.Thm_Hadamard_canonicalProductPartial_empty
import Theorems.hex_aa.hex_ae.Thm_Hadamard_canonicalProduct_at_zero
import Theorems.hex_1f.hex_7f.Thm_Hadamard_cauchy_estimate_iteratedDeriv_at_zero
import Theorems.hex_a6.hex_43.Thm_LZCBorelCaratheodory_borel_caratheodory_point

attribute [local simp] Hadamard.canonicalProductPartial_empty
attribute [local simp] Hadamard.canonicalProduct_at_zero

set_option autoImplicit false
open Complex Real Filter Topology MeasureTheory
open scoped BigOperators ComplexConjugate
set_option linter.style.longFile 2900
open Hadamard
namespace Hadamard
theorem _root_.solution (g : ℂ → ℂ) (ρ : ℝ) (hρ : 0 ≤ ρ)
    (h_entire : Differentiable ℂ g)
    (h_growth : ∀ ε > 0, ∃ r_seq : ℕ → ℝ, Filter.Tendsto r_seq Filter.atTop Filter.atTop ∧
                ∀ n : ℕ, ∀ z : ℂ, ‖z‖ = r_seq n → (g z).re < ‖z‖^(ρ + ε)) :
  ∃ p : Polynomial ℂ, (∀ z, g z = p.eval z) ∧ (p.natDegree : ℝ) ≤ ρ :=
  by
  classical
  -- For k > ρ, the k-th derivative at 0 is 0.
  have h_vanish : ∀ k : ℕ, ρ < k → iteratedDeriv k g 0 = 0 := by
    intro k hk
    -- Pick ε > 0 with ρ + ε < k
    set ε : ℝ := ((k : ℝ) - ρ) / 2
    have hεpos : 0 < ε := by
      have : 0 < (k : ℝ) - ρ := sub_pos.mpr hk
      simpa [ε] using half_pos this
    have hκε : ρ + ε < k := by
      have : ρ + ((k : ℝ) - ρ) / 2 < ρ + ((k : ℝ) - ρ) := by
        have : 0 < ((k : ℝ) - ρ) / 2 := by simpa [ε] using half_pos (sub_pos.mpr hk)
        linarith
      simpa [ε, sub_eq_add_neg, add_comm, add_left_comm, add_assoc] using this
    -- Get radii r_n with Re g(z) < ‖z‖^(ρ+ε) on the circle of radius r_n
    obtain ⟨r_seq0, hr_tendsto0, hr_bound0⟩ := h_growth ε hεpos
    -- Drop finitely many initial terms so that `r_seq n ≥ 1` for all `n`.
    have hr_ge1 : ∀ᶠ n in atTop, (1 : ℝ) ≤ r_seq0 n :=
      hr_tendsto0.eventually_ge_atTop 1
    rcases (eventually_atTop.1 hr_ge1) with ⟨N0, hN0⟩
    let r_seq : ℕ → ℝ := fun n => r_seq0 (n + N0)
    have hr_tendsto : Tendsto r_seq atTop atTop := by
      simpa [r_seq, Function.comp_def] using hr_tendsto0.comp (tendsto_add_atTop_nat N0)
    have hr_bound : ∀ n : ℕ, ∀ z : ℂ, ‖z‖ = r_seq n → (g z).re < ‖z‖^(ρ + ε) := by
      intro n z hz
      exact hr_bound0 (n + N0) z hz
    have hr_pos : ∀ n, 0 < r_seq n := by
      intro n
      have h1 : (1 : ℝ) ≤ r_seq0 (n + N0) := hN0 (n + N0) (Nat.le_add_left N0 n)
      have : (0 : ℝ) < r_seq0 (n + N0) := lt_of_lt_of_le (by norm_num) h1
      simpa [r_seq] using this
    -- Bound on the smaller circle of radius r_n/2 via Borel–Carathéodory
    have h_small_bound : ∀ n z, ‖z‖ = (r_seq n)/2 →
        ‖g z‖ ≤ 2 * (LZCBorelCaratheodory.boundaryRealSup g (r_seq n) - (g 0).re) + ‖g 0‖ := by
      intro n z hz
      -- If r_seq n = 0, then z = 0 and the inequality is trivial
      by_cases hR0 : r_seq n = 0
      · have : z = 0 := by
          have : ‖z‖ = 0 := by simp [hz, hR0]
          exact norm_eq_zero.mp this
        subst this
        have hsup : LZCBorelCaratheodory.boundaryRealSup g (r_seq n) = (g 0).re := by
          classical
          simp [LZCBorelCaratheodory.boundaryRealSup, hR0, norm_eq_zero]
        have : LZCBorelCaratheodory.boundaryRealSup g (r_seq n) - (g 0).re = 0 := by
          simp [hsup]
        simp [this]
      -- Otherwise r_seq n > 0
      have hR : 0 < r_seq n := by
        have : 0 ≤ r_seq n := by
          -- r_seq tends to +∞, so it's eventually ≥ 0
          -- For a direct proof: ‖z‖ = r_seq n / 2 ≥ 0 implies r_seq n ≥ 0
          have : 0 ≤ ‖z‖ := norm_nonneg z
          have : 0 ≤ r_seq n / 2 := by rw [← hz]; exact this
          linarith
        exact lt_of_le_of_ne this (Ne.symm hR0)
      have : (r_seq n) / 2 < r_seq n := by
        have := half_lt_self hR; simpa [one_div] using this
      have hhol : ∀ w : ℂ, ‖w‖ ≤ r_seq n → DifferentiableAt ℂ g w :=
        fun _ _ => h_entire.differentiableAt
      have h_bdd : BddAbove {x | ∃ ζ : ℂ, ‖ζ‖ = r_seq n ∧ x = (g ζ).re} := by
        -- Continuity on the compact circle gives boundedness.
        have hset_eq :
            {x : ℝ | ∃ ζ : ℂ, ‖ζ‖ = r_seq n ∧ x = (g ζ).re}
              = ((fun ζ : ℂ => (g ζ).re) '' Metric.sphere (0 : ℂ) (r_seq n)) := by
          ext x
          constructor
          · rintro ⟨ζ, hζ, rfl⟩
            refine ⟨ζ, ?_, rfl⟩
            have : dist ζ (0 : ℂ) = r_seq n := by
              simpa [dist_eq_norm] using hζ
            simpa [Metric.mem_sphere] using this
          · rintro ⟨ζ, hζ, rfl⟩
            refine ⟨ζ, ?_, rfl⟩
            have : dist ζ (0 : ℂ) = r_seq n := by
              simpa [Metric.mem_sphere] using hζ
            simpa [dist_eq_norm] using this
        have hK : IsCompact (Metric.sphere (0 : ℂ) (r_seq n)) := isCompact_sphere _ _
        have hcont : Continuous fun ζ : ℂ => (g ζ).re :=
          Complex.continuous_re.comp h_entire.continuous
        have hbdd' : BddAbove ((fun ζ : ℂ => (g ζ).re) '' Metric.sphere (0 : ℂ) (r_seq n)) :=
          (hK.image hcont).bddAbove
        simpa [hset_eq] using hbdd'
      have hbc :=
        borel_caratheodory_point g (r_seq n) ((r_seq n) / 2) (by exact hR) this hhol h_bdd z
          (by simp [hz])
      -- Simplify the geometric factor when r = R/2
      have hfactor : (2 * ((r_seq n) / 2) / (r_seq n - (r_seq n) / 2)) = (2 : ℝ) := by
        have hR0' : r_seq n ≠ 0 := ne_of_gt hR
        field_simp [hR0']
        norm_num
      simpa [hfactor, mul_comm, mul_left_comm, mul_assoc] using hbc
    -- Cauchy estimates on radius r_n/2
    have h_cauchy : ∀ n, ‖iteratedDeriv k g 0‖ ≤
        (k.factorial : ℝ)
          * (2 * (LZCBorelCaratheodory.boundaryRealSup g (r_seq n) - (g 0).re) + ‖g 0‖)
        / (r_seq n / 2) ^ k := by
      intro n
      have hDiff : DiffContOnCl ℂ g (Metric.ball 0 (r_seq n / 2)) :=
        ⟨h_entire.differentiableOn, h_entire.continuous.continuousOn⟩
      have hM : ∀ z ∈ Metric.sphere (0 : ℂ) (r_seq n / 2), ‖g z‖
          ≤ 2 * (LZCBorelCaratheodory.boundaryRealSup g (r_seq n) - (g 0).re) + ‖g 0‖ := by
        intro z hz
        have := hz
        simpa [Metric.mem_sphere, dist_eq_norm]
          using (h_small_bound n z (by simpa [Metric.mem_sphere, dist_eq_norm] using hz))
      have hR : 0 < r_seq n := hr_pos n
      have : 0 < r_seq n / 2 := half_pos hR
      exact cauchy_estimate_iteratedDeriv_at_zero g this hDiff hM k
    -- Compare the boundary supremum of `Re g` with the given growth bound.
    have hA_le : ∀ n, LZCBorelCaratheodory.boundaryRealSup g (r_seq n) ≤ (r_seq n) ^ (ρ + ε) := by
      intro n
      have h1 : ∀ ζ : ℂ, ‖ζ‖ = r_seq n → (g ζ).re ≤ (r_seq n) ^ (ρ + ε) := by
        intro ζ hζ
        have hlt : (g ζ).re < ‖ζ‖ ^ (ρ + ε) := hr_bound n ζ hζ
        simpa [hζ] using le_of_lt hlt
      unfold LZCBorelCaratheodory.boundaryRealSup
      refine csSup_le ?_ ?_
      · refine ⟨(g (r_seq n : ℂ)).re, ?_⟩
        refine ⟨(r_seq n : ℂ), ?_, rfl⟩
        have : 0 ≤ r_seq n := le_of_lt (hr_pos n)
        simp [this]
      · rintro _ ⟨ζ, hζ, rfl⟩
        exact h1 ζ hζ
    -- Let `B n` be the numeric bound; show `B n → 0` as `n → ∞`.
    set B : ℕ → ℝ := fun n => (k.factorial : ℝ)
        * (2 * ((r_seq n) ^ (ρ + ε) - (g 0).re) + ‖g 0‖) / (r_seq n / 2) ^ k
    have h_deriv_le_B : ∀ n, ‖iteratedDeriv k g 0‖ ≤ B n := by
      intro n
      have h_cauchy_n := h_cauchy n
      have hdiff_le : LZCBorelCaratheodory.boundaryRealSup g (r_seq n) - (g 0).re
          ≤ (r_seq n : ℝ) ^ (ρ + ε) - (g 0).re :=
        sub_le_sub_right (hA_le n) _
      have hinner :
          2 * (LZCBorelCaratheodory.boundaryRealSup g (r_seq n) - (g 0).re) + ‖g 0‖
          ≤ 2 * ((r_seq n : ℝ) ^ (ρ + ε) - (g 0).re) + ‖g 0‖ :=
        add_le_add (mul_le_mul_of_nonneg_left hdiff_le (by norm_num)) le_rfl
      have hnum_le : (k.factorial : ℝ)
          * (2 * (LZCBorelCaratheodory.boundaryRealSup g (r_seq n) - (g 0).re) + ‖g 0‖)
          ≤ (k.factorial : ℝ)
            * (2 * ((r_seq n : ℝ) ^ (ρ + ε) - (g 0).re) + ‖g 0‖) :=
        mul_le_mul_of_nonneg_left hinner (by exact_mod_cast Nat.cast_nonneg k.factorial)
      have hden_nonneg : 0 ≤ (r_seq n / 2 : ℝ) ^ k := by
        exact pow_nonneg (le_of_lt (half_pos (hr_pos n))) _
      have hdiv_le :
          (k.factorial : ℝ)
              * (2 * (LZCBorelCaratheodory.boundaryRealSup g (r_seq n) - (g 0).re) + ‖g 0‖)
              / (r_seq n / 2) ^ k
          ≤ (k.factorial : ℝ)
              * (2 * ((r_seq n : ℝ) ^ (ρ + ε) - (g 0).re) + ‖g 0‖)
              / (r_seq n / 2) ^ k :=
        by
          -- Avoid lemma-name churn: rewrite `a / d` as `a * d⁻¹`.
          simpa [div_eq_mul_inv] using
            (mul_le_mul_of_nonneg_right hnum_le (inv_nonneg.mpr hden_nonneg))
      exact h_cauchy_n.trans (by simpa [B] using hdiv_le)
    -- Show `B n → 0` using `tendsto_rpow_neg_atTop`
    have hB0 : Tendsto B atTop (𝓝 0) := by
      have h1 : Tendsto (fun n => (r_seq n : ℝ) ^ (ρ + ε - k)) atTop (𝓝 0) := by
        have hy : 0 < (k : ℝ) - (ρ + ε) := by
          have : ρ + ε < (k : ℝ) := by exact_mod_cast hκε
          linarith
        simpa [sub_eq_add_neg, add_assoc, add_comm, add_left_comm, Function.comp_def]
          using (tendsto_rpow_neg_atTop hy).comp hr_tendsto
      have h2 : Tendsto (fun n => (r_seq n : ℝ) ^ (-k : ℝ)) atTop (𝓝 0) := by
        have hk_pos : (0 : ℝ) < k := lt_of_le_of_lt hρ hk
        simpa [Function.comp_def] using (tendsto_rpow_neg_atTop hk_pos).comp hr_tendsto
      have hB_eq : ∀ n, B n =
          (k.factorial : ℝ) * 2 ^ (k + 1) * (r_seq n : ℝ) ^ (ρ + ε - k)
        + (k.factorial : ℝ) * 2 ^ k * (‖g 0‖ - 2 * (g 0).re) * (r_seq n : ℝ) ^ (-k : ℝ) := by
        intro n
        have hr : 0 < r_seq n := hr_pos n
        have hden : (r_seq n / 2 : ℝ) ^ k = (r_seq n : ℝ) ^ k / (2 : ℝ) ^ k := by
          simp [div_eq_mul_inv, mul_pow, inv_pow]
        calc
          B n
              = (k.factorial : ℝ) * (2 * ((r_seq n) ^ (ρ + ε) - (g 0).re) + ‖g 0‖)
                    / (r_seq n ^ k / (2 : ℝ) ^ k) := by
                  simp [B, hden]
          _ = (k.factorial : ℝ) * (2 * ((r_seq n) ^ (ρ + ε) - (g 0).re) + ‖g 0‖)
                    * (2 : ℝ) ^ k / (r_seq n) ^ k := by
                  simp [div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm]
          _ = (k.factorial : ℝ) * 2 ^ k * (2 * ((r_seq n) ^ (ρ + ε) - (g 0).re) + ‖g 0‖)
                    / (r_seq n) ^ k := by
                  ring_nf
          _ = (k.factorial : ℝ) * 2 ^ k * (2 * (r_seq n) ^ (ρ + ε) + (‖g 0‖ - 2 * (g 0).re))
                    / (r_seq n) ^ k := by
                  ring
          _ = (k.factorial : ℝ) * 2 ^ k
                  * (2 * ((r_seq n : ℝ) ^ (ρ + ε) / (r_seq n : ℝ) ^ k)
                    + (‖g 0‖ - 2 * (g 0).re) / (r_seq n : ℝ) ^ k) := by
                  ring
          _ = (k.factorial : ℝ) * 2 ^ (k + 1) * (r_seq n : ℝ) ^ (ρ + ε - k)
              + (k.factorial : ℝ) * 2 ^ k * (‖g 0‖ - 2 * (g 0).re) * (r_seq n : ℝ) ^ (-k : ℝ) := by
                  have hquot1 :
                      (r_seq n : ℝ) ^ (ρ + ε) / (r_seq n : ℝ) ^ k =
                        (r_seq n : ℝ) ^ (ρ + ε - k) := by
                    simpa [Real.rpow_natCast] using (Real.rpow_sub hr (ρ + ε) (k : ℝ)).symm
                  have hquot2 :
                      (‖g 0‖ - 2 * (g 0).re) / (r_seq n : ℝ) ^ k =
                        (‖g 0‖ - 2 * (g 0).re) * (r_seq n : ℝ) ^ (-k : ℝ) := by
                    simp [div_eq_mul_inv]
                  simp [hquot1, hquot2]
                  ring_nf
      have hterm1 :
          Tendsto (fun n =>
              (k.factorial : ℝ) * 2 ^ (k + 1) * (r_seq n : ℝ) ^ (ρ + ε - k)) atTop (𝓝 0) := by
        have :
            Tendsto (fun n => ((k.factorial : ℝ) * 2 ^ (k + 1)) * (r_seq n : ℝ) ^ (ρ + ε - k))
              atTop (𝓝 0) := by
          simpa using (tendsto_const_nhds.mul h1)
        simpa [mul_assoc] using this
      have hterm2 :
          Tendsto (fun n =>
              (k.factorial : ℝ) * 2 ^ k * (‖g 0‖ - 2 * (g 0).re) * (r_seq n : ℝ) ^ (-k : ℝ))
            atTop (𝓝 0) := by
        have :
            Tendsto (fun n =>
                ((k.factorial : ℝ) * 2 ^ k * (‖g 0‖ - 2 * (g 0).re)) * (r_seq n : ℝ) ^ (-k : ℝ))
              atTop (𝓝 0) := by
          simpa using (tendsto_const_nhds.mul h2)
        simpa [mul_assoc] using this
      have hsum :
          Tendsto (fun n =>
              (k.factorial : ℝ) * 2 ^ (k + 1) * (r_seq n : ℝ) ^ (ρ + ε - k)
            + (k.factorial : ℝ) * 2 ^ k * (‖g 0‖ - 2 * (g 0).re) * (r_seq n : ℝ) ^ (-k : ℝ))
            atTop (𝓝 0) := by
        simpa using (hterm1.add hterm2)
      exact (Filter.Tendsto.congr (fun n => (hB_eq n).symm) hsum)
    -- From `‖deriv‖ ≤ B n` for all `n` and `B n → 0`, we deduce the norm is 0
    have : ‖iteratedDeriv k g 0‖ = 0 := by
      have hconst :
          Tendsto (fun _ : ℕ => ‖iteratedDeriv k g 0‖) atTop (𝓝 ‖iteratedDeriv k g 0‖) :=
        tendsto_const_nhds
      have hconst0 : Tendsto (fun _ : ℕ => ‖iteratedDeriv k g 0‖) atTop (𝓝 0) := by
        refine
          tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hB0
            (Filter.Eventually.of_forall fun _ => norm_nonneg _)
            (Filter.Eventually.of_forall fun n => h_deriv_le_B n)
      exact tendsto_nhds_unique hconst hconst0
    simpa [norm_eq_zero] using this
  -- Truncated Taylor polynomial at 0
  set N : ℕ := Nat.floor ρ
  let p : Polynomial ℂ :=
    ∑ i ∈ Finset.range (N + 1),
      Polynomial.C ((i.factorial : ℂ)⁻¹ * (iteratedDeriv i g 0)) * (Polynomial.X ^ i)
  have hg_eq : ∀ z : ℂ, g z = p.eval z := by
    intro z
    have hts := (Complex.taylorSeries_eq_of_entire' (c := 0) (z := z) h_entire).symm
    -- Only finitely many coefficients survive since `iteratedDeriv i g 0 = 0` for `i > N`.
    have hvan : ∀ n ∉ Finset.range (N + 1),
        (n.factorial : ℂ)⁻¹ * iteratedDeriv n g 0 * z ^ n = 0 := by
      intro n hn
      have hn' : N + 1 ≤ n := by
        have hnlt : ¬ n < N + 1 := by
          intro hlt
          exact hn (Finset.mem_range.mpr hlt)
        exact (not_lt).1 hnlt
      have hρ_lt_N1 : ρ < (N : ℝ) + 1 := by
        simpa [N] using (Nat.lt_floor_add_one ρ)
      have hN1_le_n : (N : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast hn'
      have hρ_lt_n : ρ < (n : ℝ) := lt_of_lt_of_le hρ_lt_N1 hN1_le_n
      have hder0 : iteratedDeriv n g 0 = 0 := h_vanish n (by simpa using hρ_lt_n)
      simp [hder0]
    have hsum : ∑' n : ℕ, (n.factorial : ℂ)⁻¹ * iteratedDeriv n g 0 * z ^ n
        = ∑ n ∈ Finset.range (N + 1), (n.factorial : ℂ)⁻¹ * iteratedDeriv n g 0 * z ^ n := by
      simpa [hvan] using (tsum_eq_sum (s := Finset.range (N + 1)) hvan)
    -- Evaluate the polynomial
    have : p.eval z = ∑ n ∈ Finset.range (N + 1),
        (n.factorial : ℂ)⁻¹ * iteratedDeriv n g 0 * z ^ n := by
      simp [p, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_pow, mul_comm]
    simpa [this, hsum] using hts
  -- Degree bound: natDegree p ≤ N ≤ ρ
  have hp_degree_le : p.natDegree ≤ N := by
    have hdeg_term : ∀ i ∈ Finset.range (N + 1),
        Polynomial.degree
            (Polynomial.C ((i.factorial : ℂ)⁻¹ * iteratedDeriv i g 0) * Polynomial.X ^ i)
          ≤ (N : WithBot ℕ) := by
      intro i hi
      have : Polynomial.degree (Polynomial.C ((i.factorial : ℂ)⁻¹ * iteratedDeriv i g 0)
            * Polynomial.X ^ i) ≤ (i : WithBot ℕ) := by
        simpa using
          (Polynomial.degree_C_mul_X_pow_le (R := ℂ) i
            (((i.factorial : ℂ)⁻¹ * iteratedDeriv i g 0)))
      have hiNat : i ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      have hi' : (i : WithBot ℕ) ≤ (N : WithBot ℕ) := by exact_mod_cast hiNat
      exact le_trans this hi'
    have : Polynomial.degree p ≤ (N : WithBot ℕ) := by
      have hsum_le_term :
          (∑ i ∈ Finset.range (N + 1),
                Polynomial.C ((i.factorial : ℂ)⁻¹ * iteratedDeriv i g 0) * Polynomial.X ^ i).degree
            ≤ (Finset.range (N + 1)).sup fun i =>
                (Polynomial.C ((i.factorial : ℂ)⁻¹ * iteratedDeriv i g 0)
                  * Polynomial.X ^ i).degree := by
        exact
          (Polynomial.degree_sum_le (s := Finset.range (N + 1))
            (f := fun i =>
              Polynomial.C ((i.factorial : ℂ)⁻¹ * iteratedDeriv i g 0) * Polynomial.X ^ i))
      have hsum_le :
          Polynomial.degree p ≤ (Finset.range (N + 1)).sup fun i =>
              (Polynomial.C ((i.factorial : ℂ)⁻¹ * iteratedDeriv i g 0)
                * Polynomial.X ^ i).degree := by
        simpa only [p] using hsum_le_term
      refine le_trans hsum_le ?_
      refine Finset.sup_le ?_
      intro i hi
      exact hdeg_term i hi
    exact (Polynomial.natDegree_le_iff_degree_le).mpr this
  refine ⟨p, hg_eq, by
    have : (p.natDegree : ℝ) ≤ (N : ℝ) := by exact_mod_cast hp_degree_le
    have : (p.natDegree : ℝ) ≤ ρ := this.trans (by exact_mod_cast Nat.floor_le hρ)
    exact this⟩
end Hadamard
