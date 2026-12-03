-- Prove2me | solution 1 for Kyprianou.Ch08.StageB.part_exercise8_2_ii_v2
-- status  : ACCEPTED   (prove)
-- author  : @pageman
-- created : 2026-12-03T09:09:18.799125+00:00
-- url     : https://prove2.me/submissions/59164209-53f8-49d9-9dff-62810ed21dcd

import Definitions.hex_c8.hex_47.Def_Kyprianou_Ch08_StageCFoundation_B
import Theorems.hex_af.hex_8d.Thm_Kyprianou_Ch08_StageB_part_exercise8_2_iii_v2
set_option autoImplicit false

open MeasureTheory ProbabilityTheory Set Filter Topology
open Kyprianou.Ch08 Kyprianou.Ch08.StageB
open scoped NNReal ENNReal

theorem solution : Kyprianou.Ch08.StageB.exercise8_2_ii := by
  intro α q x W hα1 hα2 hq hx hW
  classical
  have hα0 : (0 : ℝ) < α := by linarith
  have hαne : α ≠ 0 := ne_of_gt hα0
  -- Gamma positivity in the shifted form used throughout.
  have hΓpos' : ∀ s : ℝ, 0 ≤ s → 0 < Real.Gamma (1 + α * s) := by
    intro s hs
    apply Real.Gamma_pos_of_pos
    have h1 : 0 ≤ α * s := mul_nonneg hα0.le hs
    linarith
  have hΓpos : ∀ n : ℕ, 0 < Real.Gamma (1 + α * (n : ℝ)) :=
    fun n => hΓpos' (n : ℝ) (Nat.cast_nonneg n)
  have hdivmono : ∀ {a b c : ℝ}, 0 < c → a ≤ b → a / c ≤ b / c := by
    intro a b c hc hab
    rw [div_eq_inv_mul, div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_left hab (inv_nonneg.mpr hc.le)
  -- Factorial lower bound: Γ(1 + αn) ≥ n! for n ≥ 1, from strict monotonicity
  -- of Γ on [2, ∞).
  have hΓfact : ∀ n : ℕ, 1 ≤ n → ((Nat.factorial n : ℕ) : ℝ) ≤ Real.Gamma (1 + α * (n : ℝ)) := by
    intro n hn
    have hn1 : (1 : ℝ) + (n : ℝ) ≤ 1 + α * (n : ℝ) := by
      have h2 : (n : ℝ) ≤ α * (n : ℝ) := by
        nth_rewrite 1 [← one_mul (n : ℝ)]
        exact mul_le_mul_of_nonneg_right (by linarith : (1 : ℝ) ≤ α) (Nat.cast_nonneg n)
      linarith
    have hmem1 : (1 : ℝ) + (n : ℝ) ∈ Ici (2 : ℝ) := by
      simp only [mem_Ici]
      have h3 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      linarith
    have hmem2 : (1 : ℝ) + α * (n : ℝ) ∈ Ici (2 : ℝ) :=
      mem_Ici.mpr (le_trans (mem_Ici.mp hmem1) hn1)
    have hmono := Real.Gamma_strictMonoOn_Ici.monotoneOn hmem1 hmem2 hn1
    have hfact : Real.Gamma ((n : ℝ) + 1) = ((Nat.factorial n : ℕ) : ℝ) := Real.Gamma_nat_eq_factorial n
    rwa [show (1 : ℝ) + (n : ℝ) = (n : ℝ) + 1 by ring, hfact] at hmono
  -- Summability of the Mittag-Leffler series at every point.
  have hsumML : ∀ z : ℝ, Summable (fun n : ℕ => z ^ n / Real.Gamma (1 + α * (n : ℝ))) := by
    intro z
    refine Summable.of_norm_bounded (Real.summable_pow_div_factorial |z|) (fun n => ?_)
    by_cases hn : n = 0
    · subst hn
      simp [Real.Gamma_one]
    · have hΓ := hΓfact n (Nat.one_le_iff_ne_zero.mpr hn)
      have hfactpos : (0 : ℝ) < ((Nat.factorial n : ℕ) : ℝ) := by
        exact_mod_cast Nat.factorial_pos n
      simp only [norm_div, Real.norm_eq_abs, abs_pow, abs_of_pos (hΓpos n)]
      exact div_le_div_of_nonneg_left (pow_nonneg (abs_nonneg z) n) hfactpos hΓ
  -- Summability of the termwise derivative series at every point.
  have hsumD : ∀ z : ℝ, Summable (fun m : ℕ => ((m : ℝ) + 1) * z ^ m /
      Real.Gamma (1 + α * ((m : ℝ) + 1))) := by
    intro z
    refine Summable.of_norm_bounded (Real.summable_pow_div_factorial |z|) (fun m => ?_)
    have hΓ := hΓfact (m + 1) (Nat.le_add_left 1 m)
    have hcast : ((m + 1 : ℕ) : ℝ) = (m : ℝ) + 1 := by push_cast; ring
    rw [hcast] at hΓ
    have hfact : ((Nat.factorial (m + 1) : ℕ) : ℝ) = ((m : ℝ) + 1) * ((Nat.factorial m : ℕ) : ℝ) := by
      rw [Nat.factorial_succ]; push_cast; ring
    rw [hfact] at hΓ
    have hΓposm : 0 < Real.Gamma (1 + α * ((m : ℝ) + 1)) := hΓpos' _ (by positivity)
    have hfactpos : (0 : ℝ) < ((Nat.factorial m : ℕ) : ℝ) := by exact_mod_cast Nat.factorial_pos m
    have hm1 : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    simp only [Real.norm_eq_abs, abs_div, abs_mul, abs_pow, abs_of_pos hΓposm,
      abs_of_nonneg hm1.le]
    calc ((m : ℝ) + 1) * |z| ^ m / Real.Gamma (1 + α * ((m : ℝ) + 1))
        ≤ ((m : ℝ) + 1) * |z| ^ m / (((m : ℝ) + 1) * ((Nat.factorial m : ℕ) : ℝ)) :=
          div_le_div_of_nonneg_left (mul_nonneg hm1.le (pow_nonneg (abs_nonneg z) m))
            (by positivity) hΓ
      _ = |z| ^ m / ((Nat.factorial m : ℕ) : ℝ) := by
          rw [mul_div_mul_left _ _ hm1.ne']
  -- The derivative series as a function.
  set D : ℝ → ℝ := fun z : ℝ => ∑' m : ℕ, ((m : ℝ) + 1) * z ^ m /
    Real.Gamma (1 + α * ((m : ℝ) + 1)) with hDdef
  have hD_apply : ∀ z : ℝ, D z = ∑' m : ℕ, ((m : ℝ) + 1) * z ^ m /
      Real.Gamma (1 + α * ((m : ℝ) + 1)) := fun z => by simp only [hDdef]
  -- Continuity of the derivative series everywhere (M-test on compacts).
  have hDcontAt : ∀ z₀ : ℝ, ContinuousAt D z₀ := by
    intro z₀
    set R : ℝ := |z₀| + 1 with hRdef
    have hcont : ContinuousOn D (Icc (-R) R) := by
      rw [hDdef]
      refine continuousOn_tsum (fun m => ?_) (hsumD R) (fun m z hz => ?_)
      · exact ((continuous_const.mul (continuous_pow m)).div_const _).continuousOn
      · have hzR : |z| ≤ R := abs_le.mpr ⟨hz.1, hz.2⟩
        have hΓposm : 0 < Real.Gamma (1 + α * ((m : ℝ) + 1)) := hΓpos' _ (by positivity)
        have hm1 : (0 : ℝ) ≤ (m : ℝ) + 1 := by positivity
        simp only [Real.norm_eq_abs, abs_div, abs_mul, abs_pow, abs_of_pos hΓposm,
          abs_of_nonneg hm1]
        refine hdivmono hΓposm ?_
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg z) hzR m) hm1
    refine hcont.continuousAt ?_
    rw [hRdef]
    refine Icc_mem_nhds ?_ ?_
    · have h1 : -|z₀| ≤ z₀ := neg_abs_le z₀
      linarith [abs_nonneg z₀]
    · have h1 : z₀ ≤ |z₀| := le_abs_self z₀
      linarith [abs_nonneg z₀]
  have hDcont : Continuous D := continuous_iff_continuousAt.mpr hDcontAt
  -- Termwise integration of the derivative series over an interval.
  have hIntIoc : ∀ a b : ℝ, a ≤ b → (∫ t in Ioc a b, D t) =
      ∑' m : ℕ, (b ^ (m + 1) - a ^ (m + 1)) / Real.Gamma (1 + α * ((m : ℝ) + 1)) := by
    intro a b hab
    set R : ℝ := max |a| |b| with hRdef
    have hRnn : 0 ≤ R := le_trans (abs_nonneg a) (le_max_left _ _)
    have hterm : ∀ m : ℕ, (∫ t in Ioc a b, ((m : ℝ) + 1) * t ^ m /
        Real.Gamma (1 + α * ((m : ℝ) + 1))) =
        (b ^ (m + 1) - a ^ (m + 1)) / Real.Gamma (1 + α * ((m : ℝ) + 1)) := by
      intro m
      rw [← intervalIntegral.integral_of_le hab]
      have e : ∀ t : ℝ, ((m : ℝ) + 1) * t ^ m / Real.Gamma (1 + α * ((m : ℝ) + 1)) =
          (((m : ℝ) + 1) / Real.Gamma (1 + α * ((m : ℝ) + 1))) * t ^ m :=
        fun t => by ring
      rw [intervalIntegral.integral_congr (fun t _ => e t),
        intervalIntegral.integral_const_mul, integral_pow]
      have hm1 : ((m : ℝ) + 1) ≠ 0 := by positivity
      field_simp
    have hInt : ∀ m : ℕ, Integrable (fun t : ℝ => ((m : ℝ) + 1) * t ^ m /
        Real.Gamma (1 + α * ((m : ℝ) + 1))) (volume.restrict (Ioc a b)) := by
      intro m
      exact ((continuous_const.mul (continuous_pow m)).div_const _).continuousOn
        |>.integrableOn_Icc.mono_set Ioc_subset_Icc_self
    have hNormSum : Summable (fun m : ℕ => ∫ t in Ioc a b,
        ‖((m : ℝ) + 1) * t ^ m / Real.Gamma (1 + α * ((m : ℝ) + 1))‖) := by
      refine Summable.of_norm_bounded ((Real.summable_pow_div_factorial R).mul_left (b - a))
        (fun m => ?_)
      have hΓ := hΓfact (m + 1) (Nat.le_add_left 1 m)
      have hcast : ((m + 1 : ℕ) : ℝ) = (m : ℝ) + 1 := by push_cast; ring
      rw [hcast] at hΓ
      have hfact : ((Nat.factorial (m + 1) : ℕ) : ℝ) = ((m : ℝ) + 1) * ((Nat.factorial m : ℕ) : ℝ) := by
        rw [Nat.factorial_succ]; push_cast; ring
      rw [hfact] at hΓ
      have hΓposm : 0 < Real.Gamma (1 + α * ((m : ℝ) + 1)) := hΓpos' _ (by positivity)
      have hfactpos : (0 : ℝ) < ((Nat.factorial m : ℕ) : ℝ) := by exact_mod_cast Nat.factorial_pos m
      have hm1 : (0 : ℝ) < (m : ℝ) + 1 := by positivity
      have hpoint : ∀ t : ℝ, t ∈ Ioc a b →
          ‖((m : ℝ) + 1) * t ^ m / Real.Gamma (1 + α * ((m : ℝ) + 1))‖ ≤
          ((m : ℝ) + 1) * R ^ m / Real.Gamma (1 + α * ((m : ℝ) + 1)) := by
        intro t ht
        have htR : |t| ≤ R := by
          rw [abs_le]
          constructor
          · have h1 : -R ≤ a := by
              have h2 : |a| ≤ R := le_max_left _ _
              have h3 : -|a| ≤ a := neg_abs_le a
              linarith
            linarith [ht.1]
          · have h1 : b ≤ R := le_trans (le_abs_self b) (le_max_right _ _)
            linarith [ht.2]
        simp only [Real.norm_eq_abs, abs_div, abs_mul, abs_pow, abs_of_pos hΓposm,
          abs_of_nonneg hm1.le]
        refine hdivmono hΓposm ?_
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg t) htR m) hm1.le
      have hIntNorm : IntegrableOn (fun t : ℝ => ‖((m : ℝ) + 1) * t ^ m /
          Real.Gamma (1 + α * ((m : ℝ) + 1))‖) (Ioc a b) volume :=
        (hInt m).norm
      rw [Real.norm_eq_abs, abs_of_nonneg (setIntegral_nonneg measurableSet_Ioc
        (fun t _ => norm_nonneg _))]
      calc ∫ t in Ioc a b, ‖((m : ℝ) + 1) * t ^ m /
            Real.Gamma (1 + α * ((m : ℝ) + 1))‖
          ≤ ∫ t in Ioc a b, ((m : ℝ) + 1) * R ^ m /
            Real.Gamma (1 + α * ((m : ℝ) + 1)) :=
            setIntegral_mono_on hIntNorm
              ((continuousOn_const).integrableOn_Icc.mono_set Ioc_subset_Icc_self)
              measurableSet_Ioc (fun t ht => hpoint t ht)
        _ = ((m : ℝ) + 1) * R ^ m / Real.Gamma (1 + α * ((m : ℝ) + 1)) * (b - a) := by
            rw [setIntegral_const, smul_eq_mul]
            simp only [Measure.real, Real.volume_Ioc,
              ENNReal.toReal_ofReal (sub_nonneg.mpr hab)]
            ring
        _ ≤ (b - a) * (R ^ m / ((Nat.factorial m : ℕ) : ℝ)) := by
            have hle : ((m : ℝ) + 1) * R ^ m / Real.Gamma (1 + α * ((m : ℝ) + 1)) ≤
                R ^ m / ((Nat.factorial m : ℕ) : ℝ) := by
              calc ((m : ℝ) + 1) * R ^ m / Real.Gamma (1 + α * ((m : ℝ) + 1))
                  ≤ ((m : ℝ) + 1) * R ^ m / (((m : ℝ) + 1) * ((Nat.factorial m : ℕ) : ℝ)) :=
                    div_le_div_of_nonneg_left
                      (mul_nonneg hm1.le (pow_nonneg hRnn m)) (by positivity) hΓ
                _ = R ^ m / ((Nat.factorial m : ℕ) : ℝ) := by
                    rw [mul_div_mul_left _ _ hm1.ne']
            exact le_trans (mul_le_mul_of_nonneg_right hle (sub_nonneg.mpr hab))
              (le_of_eq (mul_comm _ _))
    have hsum := integral_tsum_of_summable_integral_norm hInt hNormSum
    -- hsum : ∑' m, ∫ termD m = ∫ t, ∑' m, termD m t (over the restricted measure)
    rw [hDdef] at *
    -- after unfolding D, the goal's integrand is the tsum of termD
    simp only [] at hsum ⊢
    rw [← hsum]
    exact tsum_congr hterm
  -- The Mittag-Leffler function as 1 + the integral of its derivative series.
  have hML : ∀ z : ℝ, mittagLeffler α z =
      1 + ∑' m : ℕ, z ^ (m + 1) / Real.Gamma (1 + α * ((m : ℝ) + 1)) := by
    intro z
    have hsum := hsumML z
    have hshift := (Summable.sum_add_tsum_nat_add 1 hsum).symm
    show (∑' n : ℕ, z ^ n / Real.Gamma (1 + α * (n : ℝ))) =
      1 + ∑' m : ℕ, z ^ (m + 1) / Real.Gamma (1 + α * ((m : ℝ) + 1))
    rw [hshift, Finset.sum_range_one]
    have hf0 : z ^ 0 / Real.Gamma (1 + α * ((0 : ℕ) : ℝ)) = 1 := by
      simp only [Nat.cast_zero, mul_zero, add_zero, pow_zero, Real.Gamma_one, div_one]
    rw [hf0]
    congr 1
    refine tsum_congr (fun m => ?_)
    show z ^ (m + 1) / Real.Gamma (1 + α * ((m + 1 : ℕ) : ℝ)) =
      z ^ (m + 1) / Real.Gamma (1 + α * ((m : ℝ) + 1))
    have hcast : ((m + 1 : ℕ) : ℝ) = (m : ℝ) + 1 := by push_cast; ring
    rw [hcast]
  have hFval : ∀ z : ℝ, (∫ t in (0 : ℝ)..z, D t) = mittagLeffler α z - 1 := by
    intro z
    rw [hML z, add_sub_cancel_left]
    by_cases hz : 0 ≤ z
    · rw [intervalIntegral.integral_of_le hz, hIntIoc 0 z hz]
      refine tsum_congr (fun m => ?_)
      rw [zero_pow (Nat.succ_ne_zero m), sub_zero]
    · push_neg at hz
      have hz' : z ≤ 0 := hz.le
      rw [intervalIntegral.integral_symm, intervalIntegral.integral_of_le hz',
        hIntIoc z 0 hz']
      have hneg : (∑' m : ℕ, ((0 : ℝ) ^ (m + 1) - z ^ (m + 1)) /
          Real.Gamma (1 + α * ((m : ℝ) + 1))) =
          -∑' m : ℕ, z ^ (m + 1) / Real.Gamma (1 + α * ((m : ℝ) + 1)) := by
        calc (∑' m : ℕ, ((0 : ℝ) ^ (m + 1) - z ^ (m + 1)) /
              Real.Gamma (1 + α * ((m : ℝ) + 1)))
            = ∑' m : ℕ, (-1) * (z ^ (m + 1) / Real.Gamma (1 + α * ((m : ℝ) + 1))) := by
              refine tsum_congr (fun m => ?_)
              rw [zero_pow (Nat.succ_ne_zero m), zero_sub, neg_div, neg_one_mul]
          _ = (-1) * ∑' m : ℕ, z ^ (m + 1) / Real.Gamma (1 + α * ((m : ℝ) + 1)) :=
              tsum_mul_left
          _ = -∑' m : ℕ, z ^ (m + 1) / Real.Gamma (1 + α * ((m : ℝ) + 1)) :=
              neg_one_mul _
      rw [hneg, neg_neg]
  have hFderiv : ∀ z : ℝ, HasDerivAt (fun u : ℝ => ∫ t in (0 : ℝ)..u, D t) (D z) z := by
    intro z
    refine intervalIntegral.integral_hasDerivAt_right ?_ ?_ (hDcontAt z)
    · exact ((hDcont.continuousOn).mono (subset_univ _)).intervalIntegrable
    · exact hDcont.stronglyMeasurableAtFilter volume (𝓝 z)
  have hderivML : ∀ z : ℝ, deriv (mittagLeffler α) z = D z := by
    intro z
    have hfun : mittagLeffler α = fun u : ℝ => 1 + ∫ t in (0 : ℝ)..u, D t := by
      funext u
      show mittagLeffler α u = 1 + ∫ t in (0 : ℝ)..u, D t
      rw [hFval u]
      ring
    rw [hfun]
    exact ((hFderiv z).const_add 1).deriv
  -- Series form of the candidate on the nonnegative half-line.
  have hVseries : ∀ y : ℝ, 0 ≤ y → α * y ^ (α - 1) * D (q * y ^ α) =
      ∑' m : ℕ, α * ((m : ℝ) + 1) * q ^ m * y ^ (α * ((m : ℝ) + 1) - 1) /
        Real.Gamma (1 + α * ((m : ℝ) + 1)) := by
    intro y hy
    by_cases hy0 : y = 0
    · subst hy0
      have e1 : (0 : ℝ) ^ (α - 1) = 0 := Real.zero_rpow (by linarith : α - 1 ≠ 0)
      have e2 : ∀ m : ℕ, α * ((m : ℝ) + 1) * q ^ m * (0 : ℝ) ^ (α * ((m : ℝ) + 1) - 1) /
          Real.Gamma (1 + α * ((m : ℝ) + 1)) = 0 := by
        intro m
        have hpos : α * ((m : ℝ) + 1) - 1 ≠ 0 := by
          have hm : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
          have h3 : α * (1 : ℝ) ≤ α * ((m : ℝ) + 1) :=
            mul_le_mul_of_nonneg_left (by linarith) hα0.le
          nlinarith
        rw [Real.zero_rpow hpos]
        ring
      rw [e1]
      simp only [zero_mul, mul_zero, e2, tsum_zero]
    · have hypos : 0 < y := lt_of_le_of_ne hy (Ne.symm hy0)
      rw [hD_apply, ← tsum_mul_left]
      refine tsum_congr (fun m => ?_)
      have hpow1 : (q * y ^ α) ^ m = q ^ m * y ^ (α * (m : ℝ)) := by
        rw [mul_pow, ← Real.rpow_natCast (y ^ α) m, ← Real.rpow_mul hy]
      have hpow2 : y ^ (α - 1) * y ^ (α * (m : ℝ)) = y ^ (α * ((m : ℝ) + 1) - 1) := by
        rw [← Real.rpow_add hypos]
        congr 1
        ring
      rw [hpow1]
      have hstep : α * y ^ (α - 1) * (((m : ℝ) + 1) * (q ^ m * y ^ (α * (m : ℝ))) /
          Real.Gamma (1 + α * ((m : ℝ) + 1))) =
          (α * ((m : ℝ) + 1) * q ^ m / Real.Gamma (1 + α * ((m : ℝ) + 1))) *
            (y ^ (α - 1) * y ^ (α * (m : ℝ))) := by ring
      rw [hstep, hpow2]
      ring
  -- Pointwise bound on the candidate's series terms.
  have htermV_bound : ∀ (y : ℝ) (m : ℕ), 0 ≤ y →
      α * ((m : ℝ) + 1) * q ^ m * y ^ (α * ((m : ℝ) + 1) - 1) /
        Real.Gamma (1 + α * ((m : ℝ) + 1)) ≤
      α * y ^ (α - 1) * ((q * y ^ α) ^ m / ((Nat.factorial m : ℕ) : ℝ)) := by
    intro y m hy
    by_cases hy0 : y = 0
    · subst hy0
      have hpos : α * ((m : ℝ) + 1) - 1 ≠ 0 := by
        have hm : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
        have h3 : α * (1 : ℝ) ≤ α * ((m : ℝ) + 1) :=
          mul_le_mul_of_nonneg_left (by linarith) hα0.le
        nlinarith
      rw [Real.zero_rpow hpos, Real.zero_rpow (by linarith : α - 1 ≠ 0)]
      simp
    · have hypos : 0 < y := lt_of_le_of_ne hy (Ne.symm hy0)
      have hΓ := hΓfact (m + 1) (Nat.le_add_left 1 m)
      have hcast : ((m + 1 : ℕ) : ℝ) = (m : ℝ) + 1 := by push_cast; ring
      rw [hcast] at hΓ
      have hfact : ((Nat.factorial (m + 1) : ℕ) : ℝ) = ((m : ℝ) + 1) * ((Nat.factorial m : ℕ) : ℝ) := by
        rw [Nat.factorial_succ]; push_cast; ring
      rw [hfact] at hΓ
      have hΓposm : 0 < Real.Gamma (1 + α * ((m : ℝ) + 1)) := hΓpos' _ (by positivity)
      have hfactpos : (0 : ℝ) < ((Nat.factorial m : ℕ) : ℝ) := by exact_mod_cast Nat.factorial_pos m
      have hm1 : (0 : ℝ) < (m : ℝ) + 1 := by positivity
      have hpow1 : (q * y ^ α) ^ m = q ^ m * y ^ (α * (m : ℝ)) := by
        rw [mul_pow, ← Real.rpow_natCast (y ^ α) m, ← Real.rpow_mul hy]
      have hpow2 : y ^ (α - 1) * y ^ (α * (m : ℝ)) = y ^ (α * ((m : ℝ) + 1) - 1) := by
        rw [← Real.rpow_add hypos]
        congr 1
        ring
      have hA : α * ((m : ℝ) + 1) * q ^ m * y ^ (α * ((m : ℝ) + 1) - 1) /
            Real.Gamma (1 + α * ((m : ℝ) + 1)) =
          (α * y ^ (α - 1) * (q * y ^ α) ^ m) *
            (((m : ℝ) + 1) / Real.Gamma (1 + α * ((m : ℝ) + 1))) := by
        rw [hpow1, ← hpow2]
        ring
      have hB : α * y ^ (α - 1) * ((q * y ^ α) ^ m / ((Nat.factorial m : ℕ) : ℝ)) =
          (α * y ^ (α - 1) * (q * y ^ α) ^ m) * (1 / ((Nat.factorial m : ℕ) : ℝ)) := by ring
      rw [hA, hB]
      refine mul_le_mul_of_nonneg_left ?_
        (mul_nonneg (mul_nonneg hα0.le (Real.rpow_nonneg hy _))
          (pow_nonneg (mul_nonneg hq (Real.rpow_nonneg hy _)) m))
      calc ((m : ℝ) + 1) / Real.Gamma (1 + α * ((m : ℝ) + 1))
          ≤ ((m : ℝ) + 1) / (((m : ℝ) + 1) * ((Nat.factorial m : ℕ) : ℝ)) :=
            div_le_div_of_nonneg_left hm1.le (by positivity) hΓ
        _ = 1 / ((Nat.factorial m : ℕ) : ℝ) := by
            rw [div_eq_div_iff (mul_ne_zero hm1.ne' hfactpos.ne') hfactpos.ne']
            ring
  -- Part (ii)-specific: the pointwise series for W q, from part (iii).
  have hWform : ∀ y : ℝ, 0 ≤ y → W q y =
      ∑' m : ℕ, α * ((m : ℝ) + 1) * q ^ m * y ^ (α * ((m : ℝ) + 1) - 1) /
        Real.Gamma (1 + α * ((m : ℝ) + 1)) := by
    intro y hy
    have h3 := Kyprianou.Ch08.StageB.part_exercise8_2_iii_v2 α q y W hα1 hα2 hq hy hW
    rw [h3, hderivML]
    exact hVseries y hy
  -- Termwise integral of the W series over [0, x].
  have htermVint : ∀ m : ℕ, (∫ y in Ioc (0 : ℝ) x,
      α * ((m : ℝ) + 1) * q ^ m * y ^ (α * ((m : ℝ) + 1) - 1) /
        Real.Gamma (1 + α * ((m : ℝ) + 1))) =
      q ^ m * x ^ (α * ((m : ℝ) + 1)) / Real.Gamma (1 + α * ((m : ℝ) + 1)) := by
    intro m
    have hs : (0 : ℝ) < α * ((m : ℝ) + 1) := by
      have hm1 : (0 : ℝ) < (m : ℝ) + 1 := by positivity
      positivity
    rw [← intervalIntegral.integral_of_le hx]
    have e : ∀ y : ℝ, α * ((m : ℝ) + 1) * q ^ m * y ^ (α * ((m : ℝ) + 1) - 1) /
        Real.Gamma (1 + α * ((m : ℝ) + 1)) =
        (α * ((m : ℝ) + 1) * q ^ m / Real.Gamma (1 + α * ((m : ℝ) + 1))) *
          y ^ (α * ((m : ℝ) + 1) - 1) := fun y => by ring
    rw [intervalIntegral.integral_congr (fun y _ => e y),
      intervalIntegral.integral_const_mul]
    have hint : (∫ y in (0 : ℝ)..x, y ^ (α * ((m : ℝ) + 1) - 1)) =
        x ^ (α * ((m : ℝ) + 1)) / (α * ((m : ℝ) + 1)) := by
      have h := integral_rpow (a := (0 : ℝ)) (b := x) (r := α * ((m : ℝ) + 1) - 1)
        (Or.inl (by linarith : (-1 : ℝ) < α * ((m : ℝ) + 1) - 1))
      rw [h]
      have e2 : α * ((m : ℝ) + 1) - 1 + 1 = α * ((m : ℝ) + 1) := by ring
      rw [e2, Real.zero_rpow (ne_of_gt hs), sub_zero]
    rw [hint]
    field_simp [ne_of_gt hs]
  -- Norm summability of the W series integrals on [0, x].
  have hNormSumV : Summable (fun m : ℕ => ∫ y in Ioc (0 : ℝ) x,
      ‖α * ((m : ℝ) + 1) * q ^ m * y ^ (α * ((m : ℝ) + 1) - 1) /
        Real.Gamma (1 + α * ((m : ℝ) + 1))‖) := by
    refine Summable.of_norm_bounded
      ((Real.summable_pow_div_factorial (q * x ^ α)).mul_left (x * (α * x ^ (α - 1))))
      (fun m => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (setIntegral_nonneg measurableSet_Ioc
      (fun y _ => norm_nonneg _))]
    have hfactpos : (0 : ℝ) < ((Nat.factorial m : ℕ) : ℝ) := by
      exact_mod_cast Nat.factorial_pos m
    have hIntC : IntegrableOn (fun _ : ℝ => α * x ^ (α - 1) *
        ((q * x ^ α) ^ m / ((Nat.factorial m : ℕ) : ℝ))) (Ioc 0 x) volume :=
      (continuousOn_const).integrableOn_Icc.mono_set Ioc_subset_Icc_self
    have hIntN : IntegrableOn (fun y : ℝ =>
        ‖α * ((m : ℝ) + 1) * q ^ m * y ^ (α * ((m : ℝ) + 1) - 1) /
          Real.Gamma (1 + α * ((m : ℝ) + 1))‖) (Ioc 0 x) volume := by
      have hcont : Continuous (fun y : ℝ => α * ((m : ℝ) + 1) * q ^ m *
          y ^ (α * ((m : ℝ) + 1) - 1) / Real.Gamma (1 + α * ((m : ℝ) + 1))) :=
        (continuous_const.mul (Real.continuous_rpow_const (by
          have hm0 : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
          have h1 : α * (1 : ℝ) ≤ α * ((m : ℝ) + 1) :=
            mul_le_mul_of_nonneg_left (by linarith) hα0.le
          rw [mul_one] at h1
          linarith))).div_const _
      exact (hcont.norm).integrableOn_Icc.mono_set Ioc_subset_Icc_self
    have hbound : ∀ y : ℝ, y ∈ Ioc (0 : ℝ) x →
        ‖α * ((m : ℝ) + 1) * q ^ m * y ^ (α * ((m : ℝ) + 1) - 1) /
          Real.Gamma (1 + α * ((m : ℝ) + 1))‖ ≤
        α * x ^ (α - 1) * ((q * x ^ α) ^ m / ((Nat.factorial m : ℕ) : ℝ)) := by
      intro y hy
      have hy0 : 0 ≤ y := (mem_Ioc.mp hy).1.le
      have hyx : y ≤ x := (mem_Ioc.mp hy).2
      have hnn : 0 ≤ α * ((m : ℝ) + 1) * q ^ m * y ^ (α * ((m : ℝ) + 1) - 1) /
          Real.Gamma (1 + α * ((m : ℝ) + 1)) :=
        div_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hα0.le (by positivity))
          (pow_nonneg hq m)) (Real.rpow_nonneg hy0 _)) (hΓpos' _ (by positivity)).le
      rw [Real.norm_eq_abs, abs_of_nonneg hnn]
      refine le_trans (htermV_bound y m hy0) ?_
      refine mul_le_mul
        (mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow hy0 hyx (by linarith : (0 : ℝ) ≤ α - 1)) hα0.le)
        (hdivmono hfactpos ?_) ?_ ?_
      · exact pow_le_pow_left₀ (mul_nonneg hq (Real.rpow_nonneg hy0 _))
          (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hy0 hyx hα0.le) hq) m
      · exact div_nonneg (pow_nonneg (mul_nonneg hq (Real.rpow_nonneg hy0 _)) m)
          hfactpos.le
      · exact mul_nonneg hα0.le (Real.rpow_nonneg hx _)
    calc ∫ y in Ioc (0 : ℝ) x, ‖α * ((m : ℝ) + 1) * q ^ m *
          y ^ (α * ((m : ℝ) + 1) - 1) / Real.Gamma (1 + α * ((m : ℝ) + 1))‖
        ≤ ∫ y in Ioc (0 : ℝ) x, α * x ^ (α - 1) *
            ((q * x ^ α) ^ m / ((Nat.factorial m : ℕ) : ℝ)) :=
          setIntegral_mono_on hIntN hIntC measurableSet_Ioc hbound
      _ = x * (α * x ^ (α - 1)) * ((q * x ^ α) ^ m / ((Nat.factorial m : ℕ) : ℝ)) := by
          rw [setIntegral_const, smul_eq_mul]
          simp only [Measure.real, Real.volume_Ioc, sub_zero,
            ENNReal.toReal_ofReal hx]
          ring
  -- The integral of W q over [0, x] as a series.
  have hIntVx : (∫ y in Ioc (0 : ℝ) x, W q y) =
      ∑' m : ℕ, q ^ m * x ^ (α * ((m : ℝ) + 1)) /
        Real.Gamma (1 + α * ((m : ℝ) + 1)) := by
    have hIntg : ∀ m : ℕ, Integrable (fun y : ℝ =>
        α * ((m : ℝ) + 1) * q ^ m * y ^ (α * ((m : ℝ) + 1) - 1) /
          Real.Gamma (1 + α * ((m : ℝ) + 1))) (volume.restrict (Ioc 0 x)) := by
      intro m
      have hcont : Continuous (fun y : ℝ => α * ((m : ℝ) + 1) * q ^ m *
          y ^ (α * ((m : ℝ) + 1) - 1) / Real.Gamma (1 + α * ((m : ℝ) + 1))) :=
        (continuous_const.mul (Real.continuous_rpow_const (by
          have hm0 : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
          have h1 : α * (1 : ℝ) ≤ α * ((m : ℝ) + 1) :=
            mul_le_mul_of_nonneg_left (by linarith) hα0.le
          rw [mul_one] at h1
          linarith))).div_const _
      exact hcont.integrableOn_Icc.mono_set Ioc_subset_Icc_self
    have hsum := integral_tsum_of_summable_integral_norm hIntg hNormSumV
    have step1 : (∫ y in Ioc (0 : ℝ) x, W q y) =
        ∫ y in Ioc (0 : ℝ) x, ∑' m : ℕ, α * ((m : ℝ) + 1) * q ^ m *
          y ^ (α * ((m : ℝ) + 1) - 1) / Real.Gamma (1 + α * ((m : ℝ) + 1)) :=
      setIntegral_congr_fun measurableSet_Ioc
        (fun y hy => hWform y (mem_Ioc.mp hy).1.le)
    rw [step1, ← hsum]
    exact tsum_congr htermVint
  -- Z in series form.
  have hZ : Zscale q (W q) x = 1 + q * ∑' m : ℕ, q ^ m * x ^ (α * ((m : ℝ) + 1)) /
      Real.Gamma (1 + α * ((m : ℝ) + 1)) := by
    show 1 + q * (∫ y in (0 : ℝ)..x, W q y) = _
    rw [intervalIntegral.integral_of_le hx, hIntVx]
  -- The target series is summable (factorial comparison).
  have hsumT : Summable (fun n : ℕ => q ^ n * x ^ (α * (n : ℝ)) /
      Real.Gamma (1 + α * (n : ℝ))) := by
    refine Summable.of_norm_bounded (Real.summable_pow_div_factorial (q * x ^ α))
      (fun n => ?_)
    by_cases hn : n = 0
    · subst hn
      simp [Real.Gamma_one]
    · have hΓ := hΓfact n (Nat.one_le_iff_ne_zero.mpr hn)
      have hfactpos : (0 : ℝ) < ((Nat.factorial n : ℕ) : ℝ) := by
        exact_mod_cast Nat.factorial_pos n
      have hnn : 0 ≤ q ^ n * x ^ (α * (n : ℝ)) :=
        mul_nonneg (pow_nonneg hq n) (Real.rpow_nonneg hx _)
      rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg hnn (hΓpos n).le),
        Real.rpow_mul hx, Real.rpow_natCast, ← mul_pow]
      exact div_le_div_of_nonneg_left (pow_nonneg (mul_nonneg hq (Real.rpow_nonneg hx _)) n)
        hfactpos hΓ
  -- Shifting the series: 1 + q * (tail series) = the full series.
  have hser : 1 + q * ∑' m : ℕ, q ^ m * x ^ (α * ((m : ℝ) + 1)) /
        Real.Gamma (1 + α * ((m : ℝ) + 1)) =
      ∑' n : ℕ, q ^ n * x ^ (α * (n : ℝ)) / Real.Gamma (1 + α * (n : ℝ)) := by
    have hshift := (Summable.sum_add_tsum_nat_add 1 hsumT).symm
    rw [← tsum_mul_left, hshift, Finset.sum_range_one]
    congr 1
    · simp [Real.Gamma_one]
    · refine tsum_congr (fun m => ?_)
      have hcast : ((m + 1 : ℕ) : ℝ) = (m : ℝ) + 1 := by push_cast; ring
      rw [hcast, pow_succ]
      ring
  -- The Mittag-Leffler closed form is the same series.
  have hMLser : mittagLeffler α (q * x ^ α) =
      ∑' n : ℕ, q ^ n * x ^ (α * (n : ℝ)) / Real.Gamma (1 + α * (n : ℝ)) := by
    show (∑' n : ℕ, (q * x ^ α) ^ n / Real.Gamma (1 + α * (n : ℝ))) =
      ∑' n : ℕ, q ^ n * x ^ (α * (n : ℝ)) / Real.Gamma (1 + α * (n : ℝ))
    refine tsum_congr (fun n => ?_)
    rw [mul_pow, ← Real.rpow_natCast (x ^ α) n, ← Real.rpow_mul hx]
  refine ⟨?_, ?_⟩
  · rw [hZ, hser]
  · rw [hZ, hser, hMLser]
