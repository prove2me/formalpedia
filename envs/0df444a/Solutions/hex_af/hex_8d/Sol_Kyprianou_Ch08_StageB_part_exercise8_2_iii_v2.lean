-- Prove2me | solution 1 for Kyprianou.Ch08.StageB.part_exercise8_2_iii_v2
-- status  : ACCEPTED   (prove)
-- author  : @pageman
-- created : 2026-12-03T08:54:06.393807+00:00
-- url     : https://prove2.me/submissions/0454b924-1d20-497f-bdfd-f7622d3e3662

import Definitions.hex_c8.hex_47.Def_Kyprianou_Ch08_StageCFoundation_B
import Theorems.hex_fd.hex_bf.Thm_AvramDividend_Classical_continuousOn_Ioi_eq_of_laplace_eq
set_option autoImplicit false

open MeasureTheory ProbabilityTheory Set Filter Topology
open Kyprianou.Ch08 Kyprianou.Ch08.StageB
open scoped NNReal ENNReal

theorem solution : Kyprianou.Ch08.StageB.exercise8_2_iii := by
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
  -- The right root of β^α = q is q^(1/α), a singleton root set.
  have hPhi : Phi (fun v : ℝ => v ^ α) q = q ^ (1 / α) := by
    have hset : RightRootSet (fun v : ℝ => v ^ α) q = {q ^ (1 / α)} := by
      ext β
      simp only [RightRootSet, mem_setOf_eq, mem_singleton_iff]
      constructor
      · rintro ⟨hβ0, hβα⟩
        have hβα' : β ^ α = q := hβα
        have h := Real.rpow_rpow_inv hβ0 hαne
        rw [hβα'] at h
        rw [← h, one_div]
      · intro hβ
        rw [hβ]
        refine ⟨Real.rpow_nonneg hq _, ?_⟩
        show (q ^ (1 / α)) ^ α = q
        rw [show (1 : ℝ) / α = α⁻¹ from one_div α]
        exact Real.rpow_inv_rpow hq hαne
    rw [Phi, hset]
    exact csSup_singleton _
  have hRoot : PhiIsLargestRoot (fun v : ℝ => v ^ α) q := by
    refine ⟨hq, ?_, ?_⟩
    · rw [hPhi]
      refine ⟨Real.rpow_nonneg hq _, ?_⟩
      show (q ^ (1 / α)) ^ α = q
      rw [show (1 : ℝ) / α = α⁻¹ from one_div α]
      exact Real.rpow_inv_rpow hq hαne
    · intro β hβ
      obtain ⟨hβ0, hβα⟩ := hβ
      have hβα' : β ^ α = q := hβα
      have h : β = q ^ (1 / α) := by
        have h2 := Real.rpow_rpow_inv hβ0 hαne
        rw [hβα'] at h2
        rw [← h2, one_div]
      rw [h, hPhi]
  -- The candidate scale function.
  set V : ℝ → ℝ := fun y : ℝ => if y < 0 then (0 : ℝ)
    else α * y ^ (α - 1) * deriv (mittagLeffler α) (q * y ^ α) with hVdef
  have hV_of_nonneg : ∀ y : ℝ, 0 ≤ y → V y =
      α * y ^ (α - 1) * deriv (mittagLeffler α) (q * y ^ α) := by
    intro y hy
    rw [hVdef]
    simp only [if_neg (not_lt.mpr hy)]
  have hVneg : ∀ y : ℝ, y < 0 → V y = 0 := by
    intro y hy
    rw [hVdef]
    simp only [if_pos hy]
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
  have hV_eq_series : ∀ y : ℝ, 0 ≤ y → V y =
      ∑' m : ℕ, α * ((m : ℝ) + 1) * q ^ m * y ^ (α * ((m : ℝ) + 1) - 1) /
        Real.Gamma (1 + α * ((m : ℝ) + 1)) := by
    intro y hy
    rw [hV_of_nonneg y hy, hderivML]
    exact hVseries y hy
  -- Summability of the candidate's series at every nonnegative point.
  have hsumV : ∀ y : ℝ, 0 ≤ y → Summable (fun m : ℕ =>
      α * ((m : ℝ) + 1) * q ^ m * y ^ (α * ((m : ℝ) + 1) - 1) /
        Real.Gamma (1 + α * ((m : ℝ) + 1))) := by
    intro y hy
    by_cases hy0 : y = 0
    · subst hy0
      refine Summable.congr summable_zero (fun m => ?_)
      have hpos : α * ((m : ℝ) + 1) - 1 ≠ 0 := by
        have hm : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
        have h3 : α * (1 : ℝ) ≤ α * ((m : ℝ) + 1) :=
          mul_le_mul_of_nonneg_left (by linarith) hα0.le
        nlinarith
      rw [Real.zero_rpow hpos]
      ring
    · have hypos : 0 < y := lt_of_le_of_ne hy (Ne.symm hy0)
      refine Summable.of_norm_bounded
        ((Real.summable_pow_div_factorial (q * y ^ α)).mul_left (α * y ^ (α - 1))) (fun m => ?_)
      have hΓ := hΓfact (m + 1) (Nat.le_add_left 1 m)
      have hcast : ((m + 1 : ℕ) : ℝ) = (m : ℝ) + 1 := by push_cast; ring
      rw [hcast] at hΓ
      have hfact : ((Nat.factorial (m + 1) : ℕ) : ℝ) = ((m : ℝ) + 1) * ((Nat.factorial m : ℕ) : ℝ) := by
        rw [Nat.factorial_succ]; push_cast; ring
      rw [hfact] at hΓ
      have hΓposm : 0 < Real.Gamma (1 + α * ((m : ℝ) + 1)) := hΓpos' _ (by positivity)
      have hfactpos : (0 : ℝ) < ((Nat.factorial m : ℕ) : ℝ) := by exact_mod_cast Nat.factorial_pos m
      have hm1 : (0 : ℝ) < (m : ℝ) + 1 := by positivity
      have hterm_nn : 0 ≤ α * ((m : ℝ) + 1) * q ^ m * y ^ (α * ((m : ℝ) + 1) - 1) :=
        mul_nonneg (mul_nonneg (mul_nonneg hα0.le hm1.le) (pow_nonneg hq m))
          (Real.rpow_nonneg hy _)
      rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg hterm_nn hΓposm.le)]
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
  have hVnonneg : ∀ y : ℝ, 0 ≤ V y := by
    intro y
    by_cases hy : y < 0
    · rw [hVneg y hy]
    · have hy0 : 0 ≤ y := not_lt.mp hy
      rw [hV_of_nonneg y hy0, hderivML, hD_apply]
      refine mul_nonneg (mul_nonneg hα0.le (Real.rpow_nonneg hy0 _)) ?_
      refine tsum_nonneg (fun m => ?_)
      exact div_nonneg
        (mul_nonneg (by positivity : (0 : ℝ) ≤ (m : ℝ) + 1)
          (pow_nonneg (mul_nonneg hq (Real.rpow_nonneg hy0 _)) m))
        (hΓpos' _ (by positivity)).le
  have hVcont : ContinuousOn V (Ici 0) := by
    have hexpr : ContinuousOn
        (fun y : ℝ => α * y ^ (α - 1) * D (q * y ^ α)) (Ici 0) := by
      refine ContinuousOn.mul (ContinuousOn.mul continuousOn_const ?_) ?_
      · exact (Real.continuous_rpow_const (by linarith : (0 : ℝ) ≤ α - 1)).continuousOn
      · refine hDcont.continuousOn.comp ?_ (fun y _ => mem_univ _)
        exact (continuous_const.mul (Real.continuous_rpow_const hα0.le)).continuousOn
    refine hexpr.congr (fun y hy => ?_)
    rw [hV_of_nonneg y (mem_Ici.mp hy), hderivML]
  have hVmono : MonotoneOn V (Ici 0) := by
    intro y₁ hy₁ y₂ hy₂ hle
    rw [hV_eq_series y₁ hy₁, hV_eq_series y₂ hy₂]
    refine Summable.tsum_le_tsum (fun m => ?_) (hsumV y₁ hy₁) (hsumV y₂ hy₂)
    have hΓposm : 0 < Real.Gamma (1 + α * ((m : ℝ) + 1)) := hΓpos' _ (by positivity)
    refine hdivmono hΓposm ?_
    refine mul_le_mul_of_nonneg_left ?_
      (mul_nonneg (mul_nonneg hα0.le (by positivity : (0 : ℝ) ≤ (m : ℝ) + 1))
        (pow_nonneg hq m))
    refine Real.rpow_le_rpow hy₁ hle ?_
    have hm : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
    have h3 : α * (1 : ℝ) ≤ α * ((m : ℝ) + 1) :=
      mul_le_mul_of_nonneg_left (by linarith) hα0.le
    nlinarith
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
  -- Laplace transform of the candidate.
  have hLapV : ∀ β : ℝ, Phi (fun v : ℝ => v ^ α) q < β →
      IntegrableOn (fun y : ℝ => Real.exp (-β * y) * V y) (Ioi 0) volume ∧
      (∫ y in Ioi (0 : ℝ), Real.exp (-β * y) * V y ∂volume) =
        ((fun v : ℝ => v ^ α) β - q)⁻¹ := by
    intro β hβPhi
    rw [hPhi] at hβPhi
    have hβpos : 0 < β := lt_of_le_of_lt (Real.rpow_nonneg hq _) hβPhi
    have hqβ : q < β ^ α := by
      have h1 : (q ^ (1 / α)) ^ α = q := by
        rw [show (1 : ℝ) / α = α⁻¹ from one_div α]
        exact Real.rpow_inv_rpow hq hαne
      have h2 : (q ^ (1 / α)) ^ α < β ^ α :=
        Real.rpow_lt_rpow (Real.rpow_nonneg hq _) hβPhi hα0
      rwa [h1] at h2
    -- Pointwise series expansion of the integrand on (0, ∞).
    have hpt : ∀ y : ℝ, 0 < y → Real.exp (-β * y) * V y =
        ∑' m : ℕ, Real.exp (-β * y) * (α * ((m : ℝ) + 1) * q ^ m *
          y ^ (α * ((m : ℝ) + 1) - 1) / Real.Gamma (1 + α * ((m : ℝ) + 1))) := by
      intro y hy
      rw [hV_eq_series y hy.le, ← tsum_mul_left]
    -- Each term: integrability and Laplace value.
    have hgm : ∀ m : ℕ, IntegrableOn (fun y : ℝ => Real.exp (-β * y) *
        (α * ((m : ℝ) + 1) * q ^ m * y ^ (α * ((m : ℝ) + 1) - 1) /
          Real.Gamma (1 + α * ((m : ℝ) + 1)))) (Ioi 0) volume ∧
        (∫ y in Ioi (0 : ℝ), Real.exp (-β * y) *
          (α * ((m : ℝ) + 1) * q ^ m * y ^ (α * ((m : ℝ) + 1) - 1) /
            Real.Gamma (1 + α * ((m : ℝ) + 1))) ∂volume) =
          q ^ m * (1 / β) ^ (α * ((m : ℝ) + 1)) := by
      intro m
      have hs : (0 : ℝ) < α * ((m : ℝ) + 1) := by
        have hm1 : (0 : ℝ) < (m : ℝ) + 1 := by positivity
        positivity
      set C : ℝ := α * ((m : ℝ) + 1) * q ^ m / Real.Gamma (1 + α * ((m : ℝ) + 1)) with hCdef
      have hbase : IntegrableOn (fun y : ℝ => y ^ (α * ((m : ℝ) + 1) - 1) *
          Real.exp (-β * y ^ (1 : ℝ))) (Ioi 0) volume :=
        integrableOn_rpow_mul_exp_neg_mul_rpow (s := α * ((m : ℝ) + 1) - 1) (p := 1)
          (b := β) (by linarith) one_pos hβpos
      have hcong : ∀ y : ℝ, y ∈ Ioi (0 : ℝ) →
          C * (y ^ (α * ((m : ℝ) + 1) - 1) * Real.exp (-β * y ^ (1 : ℝ))) =
          Real.exp (-β * y) * (α * ((m : ℝ) + 1) * q ^ m *
            y ^ (α * ((m : ℝ) + 1) - 1) / Real.Gamma (1 + α * ((m : ℝ) + 1))) := by
        intro y _
        rw [Real.rpow_one, hCdef]
        ring
      have hint : IntegrableOn (fun y : ℝ => Real.exp (-β * y) *
          (α * ((m : ℝ) + 1) * q ^ m * y ^ (α * ((m : ℝ) + 1) - 1) /
            Real.Gamma (1 + α * ((m : ℝ) + 1)))) (Ioi 0) volume :=
        IntegrableOn.congr_fun (hbase.const_mul C) hcong measurableSet_Ioi
      refine ⟨hint, ?_⟩
      have hGam : Real.Gamma (1 + α * ((m : ℝ) + 1)) =
          α * ((m : ℝ) + 1) * Real.Gamma (α * ((m : ℝ) + 1)) := by
        rw [show (1 : ℝ) + α * ((m : ℝ) + 1) = α * ((m : ℝ) + 1) + 1 by ring]
        exact Real.Gamma_add_one (ne_of_gt hs)
      have step1 : (∫ y in Ioi (0 : ℝ), Real.exp (-β * y) *
            (α * ((m : ℝ) + 1) * q ^ m * y ^ (α * ((m : ℝ) + 1) - 1) /
              Real.Gamma (1 + α * ((m : ℝ) + 1))) ∂volume) =
          C * (∫ y in Ioi (0 : ℝ), y ^ (α * ((m : ℝ) + 1) - 1) *
            Real.exp (-(β * y)) ∂volume) := by
        rw [← integral_const_mul]
        refine setIntegral_congr_fun measurableSet_Ioi (fun y _ => ?_)
        show Real.exp (-β * y) * (α * ((m : ℝ) + 1) * q ^ m *
            y ^ (α * ((m : ℝ) + 1) - 1) / Real.Gamma (1 + α * ((m : ℝ) + 1))) =
          C * (y ^ (α * ((m : ℝ) + 1) - 1) * Real.exp (-(β * y)))
        rw [hCdef, neg_mul]
        ring
      have hΓs : Real.Gamma (α * ((m : ℝ) + 1)) ≠ 0 :=
        (Real.Gamma_pos_of_pos hs).ne'
      have hm1 : ((m : ℝ) + 1) ≠ 0 := by positivity
      have hprod : α * ((m : ℝ) + 1) * Real.Gamma (α * ((m : ℝ) + 1)) ≠ 0 :=
        mul_ne_zero (mul_ne_zero hαne hm1) hΓs
      rw [step1, Real.integral_rpow_mul_exp_neg_mul_Ioi hs hβpos, hCdef, hGam]
      field_simp [hprod]
    -- Norm integrals are the same values (terms are nonnegative on (0, ∞)).
    have hnorm_int : ∀ m : ℕ, (∫ y in Ioi (0 : ℝ),
        ‖Real.exp (-β * y) * (α * ((m : ℝ) + 1) * q ^ m *
          y ^ (α * ((m : ℝ) + 1) - 1) / Real.Gamma (1 + α * ((m : ℝ) + 1)))‖ ∂volume) =
        q ^ m * (1 / β) ^ (α * ((m : ℝ) + 1)) := by
      intro m
      rw [← (hgm m).2]
      refine setIntegral_congr_fun measurableSet_Ioi (fun y hy => ?_)
      refine Real.norm_of_nonneg ?_
      have hy0 : 0 ≤ y := (mem_Ioi.mp hy).le
      refine mul_nonneg (Real.exp_pos _).le ?_
      refine div_nonneg ?_ (hΓpos' _ (by positivity)).le
      exact mul_nonneg (mul_nonneg (mul_nonneg hα0.le (by positivity))
        (pow_nonneg hq m)) (Real.rpow_nonneg hy0 _)
    -- Geometric resummation data.
    have hβα : (1 / β : ℝ) ^ α = (β ^ α)⁻¹ := by
      rw [Real.div_rpow (by norm_num : (0 : ℝ) ≤ 1) hβpos.le, Real.one_rpow, one_div]
    have hr0 : 0 ≤ q * (1 / β) ^ α :=
      mul_nonneg hq (Real.rpow_nonneg (by positivity : (0 : ℝ) ≤ 1 / β) _)
    have hr1 : q * (1 / β) ^ α < 1 := by
      rw [hβα, ← div_eq_mul_inv]
      have hβa0 : (0 : ℝ) < β ^ α := Real.rpow_pos_of_pos hβpos _
      exact (div_lt_one hβa0).mpr hqβ
    have hgeom : ∀ m : ℕ, (1 / β) ^ α * (q * (1 / β) ^ α) ^ m =
        q ^ m * (1 / β) ^ (α * ((m : ℝ) + 1)) := by
      intro m
      have e1 : (1 / β : ℝ) ^ (α * ((m : ℝ) + 1)) =
          ((1 / β) ^ α) ^ (m : ℝ) * (1 / β) ^ α := by
        rw [show α * ((m : ℝ) + 1) = α * (m : ℝ) + α by ring,
          Real.rpow_add (by positivity : (0 : ℝ) < 1 / β),
          Real.rpow_mul (by positivity : (0 : ℝ) ≤ 1 / β)]
      rw [mul_pow, e1, Real.rpow_natCast ((1 / β) ^ α) m,
        mul_comm ((1 / β) ^ α) (q ^ m * ((1 / β) ^ α) ^ m), mul_assoc]
    have hNormSum : Summable (fun m : ℕ => ∫ y in Ioi (0 : ℝ),
        ‖Real.exp (-β * y) * (α * ((m : ℝ) + 1) * q ^ m *
          y ^ (α * ((m : ℝ) + 1) - 1) / Real.Gamma (1 + α * ((m : ℝ) + 1)))‖ ∂volume) := by
      have hgeo : Summable (fun m : ℕ => (1 / β) ^ α * (q * (1 / β) ^ α) ^ m) :=
        (summable_geometric_of_lt_one hr0 hr1).mul_left _
      refine Summable.congr hgeo (fun m => ?_)
      rw [hgeom m, hnorm_int m]
    have hFint : ∀ m : ℕ, Integrable (fun y : ℝ => Real.exp (-β * y) *
        (α * ((m : ℝ) + 1) * q ^ m * y ^ (α * ((m : ℝ) + 1) - 1) /
          Real.Gamma (1 + α * ((m : ℝ) + 1)))) (volume.restrict (Ioi 0)) :=
      fun m => (hgm m).1
    -- Integrability of the full integrand, via the finite integral of the norm.
    have hIntOn : IntegrableOn (fun y : ℝ => Real.exp (-β * y) * V y) (Ioi 0)
        volume := by
      refine IntegrableOn.congr_fun ?_ (fun y hy => (hpt y (mem_Ioi.mp hy)).symm)
        measurableSet_Ioi
      refine ⟨?_, ?_⟩
      · have hexpcont : Continuous (fun y : ℝ => Real.exp (-β * y)) := by fun_prop
        have hcont : ContinuousOn (fun y : ℝ => Real.exp (-β * y) * V y) (Ioi 0) :=
          hexpcont.continuousOn.mul (hVcont.mono Ioi_subset_Ici_self)
        refine (hcont.aestronglyMeasurable measurableSet_Ioi).congr ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
        exact hpt y (mem_Ioi.mp hy)
      · show (∫⁻ y in Ioi (0 : ℝ), ‖∑' m : ℕ, Real.exp (-β * y) *
            (α * ((m : ℝ) + 1) * q ^ m * y ^ (α * ((m : ℝ) + 1) - 1) /
              Real.Gamma (1 + α * ((m : ℝ) + 1)))‖ₑ ∂volume) < ∞
        have hstep : ∀ y : ℝ, 0 < y → ‖∑' m : ℕ, Real.exp (-β * y) *
              (α * ((m : ℝ) + 1) * q ^ m * y ^ (α * ((m : ℝ) + 1) - 1) /
                Real.Gamma (1 + α * ((m : ℝ) + 1)))‖ₑ ≤
            ∑' m : ℕ, ‖Real.exp (-β * y) * (α * ((m : ℝ) + 1) * q ^ m *
              y ^ (α * ((m : ℝ) + 1) - 1) / Real.Gamma (1 + α * ((m : ℝ) + 1)))‖ₑ :=
          fun y _ => enorm_tsum_le_tsum_enorm
        calc (∫⁻ y in Ioi (0 : ℝ), ‖∑' m : ℕ, Real.exp (-β * y) *
              (α * ((m : ℝ) + 1) * q ^ m * y ^ (α * ((m : ℝ) + 1) - 1) /
                Real.Gamma (1 + α * ((m : ℝ) + 1)))‖ₑ ∂volume)
            ≤ ∫⁻ y in Ioi (0 : ℝ), ∑' m : ℕ, ‖Real.exp (-β * y) *
                (α * ((m : ℝ) + 1) * q ^ m * y ^ (α * ((m : ℝ) + 1) - 1) /
                  Real.Gamma (1 + α * ((m : ℝ) + 1)))‖ₑ ∂volume := by
              refine lintegral_mono_ae ?_
              filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
              exact hstep y (mem_Ioi.mp hy)
          _ = ∑' m : ℕ, ∫⁻ y in Ioi (0 : ℝ), ‖Real.exp (-β * y) *
                (α * ((m : ℝ) + 1) * q ^ m * y ^ (α * ((m : ℝ) + 1) - 1) /
                  Real.Gamma (1 + α * ((m : ℝ) + 1)))‖ₑ ∂volume :=
              lintegral_tsum (fun m =>
                (hFint m).aestronglyMeasurable.aemeasurable.enorm)
          _ = ENNReal.ofReal (∑' m : ℕ, ∫ y in Ioi (0 : ℝ),
                ‖Real.exp (-β * y) * (α * ((m : ℝ) + 1) * q ^ m *
                  y ^ (α * ((m : ℝ) + 1) - 1) / Real.Gamma (1 + α * ((m : ℝ) + 1)))‖
                ∂volume) := by
              rw [ENNReal.ofReal_tsum_of_nonneg
                (fun m => integral_nonneg (fun y => norm_nonneg _)) hNormSum]
              exact tsum_congr (fun m => (ofReal_integral_norm_eq_lintegral_enorm (hFint m)).symm)
          _ < ∞ := ENNReal.ofReal_lt_top
    refine ⟨hIntOn, ?_⟩
    have h1 : (∫ y in Ioi (0 : ℝ), Real.exp (-β * y) * V y ∂volume) =
        ∫ y in Ioi (0 : ℝ), (∑' m : ℕ, Real.exp (-β * y) *
          (α * ((m : ℝ) + 1) * q ^ m * y ^ (α * ((m : ℝ) + 1) - 1) /
            Real.Gamma (1 + α * ((m : ℝ) + 1)))) ∂volume :=
      setIntegral_congr_fun measurableSet_Ioi (fun y hy => hpt y (mem_Ioi.mp hy))
    have h2 := (integral_tsum_of_summable_integral_norm hFint hNormSum).symm
    rw [h1, h2, tsum_congr (fun m => (hgm m).2), tsum_congr (fun m => (hgeom m).symm), tsum_mul_left,
      tsum_geometric_of_lt_one hr0 hr1, hβα]
    show (β ^ α)⁻¹ * (1 - q * (β ^ α)⁻¹)⁻¹ = ((fun v : ℝ => v ^ α) β - q)⁻¹
    have hβa0 : (0 : ℝ) < β ^ α := Real.rpow_pos_of_pos hβpos _
    have hne : β ^ α - q ≠ 0 := ne_of_gt (sub_pos.mpr hqβ)
    field_simp [hβa0.ne', hne]
  have hWq : IsQScale (fun v : ℝ => v ^ α) q (W q) := hW q hq
  have hVq : IsQScale (fun v : ℝ => v ^ α) q V :=
    ⟨hRoot, hVneg, hVnonneg, hVcont, hVmono, fun β hβ0 hβPhi => hLapV β hβPhi⟩
  rcases hWq with ⟨-, hnegW, hnonnegW, hcontW, -, hlapW⟩
  rcases hVq with ⟨-, -, hVnonneg', hcontV, -, hlapV⟩
  -- Laplace uniqueness: W q = V on (0, ∞).
  have hEqIoi : ∀ y : ℝ, 0 < y → W q y = V y := by
    refine AvramDividend.Classical.continuousOn_Ioi_eq_of_laplace_eq (W q) V
      (Phi (fun v : ℝ => v ^ α) q) ?_ ?_ ?_ ?_ ?_
    · exact hcontW.mono Ioi_subset_Ici_self
    · exact hcontV.mono Ioi_subset_Ici_self
    · intro y _; exact hnonnegW y
    · intro y _; exact hVnonneg' y
    · intro θ hθ
      have hθ0 : 0 ≤ θ := le_trans (by rw [hPhi]; exact Real.rpow_nonneg hq _) hθ.le
      rcases hlapW θ hθ0 hθ with ⟨hiW, hvW⟩
      rcases hlapV θ hθ0 hθ with ⟨hiV, hvV⟩
      exact ⟨hiW, hiV, by rw [hvW, hvV]⟩
  -- Continuity on [0, ∞) extends the equality to 0.
  have hEq0 : W q 0 = V 0 := by
    have htend : Tendsto (fun n : ℕ => (1 : ℝ) / (n + 1)) atTop (nhdsWithin 0 (Ici 0)) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨tendsto_one_div_add_atTop_nhds_zero_nat, ?_⟩
      filter_upwards with n
      simp only [mem_Ici]
      positivity
    have hcwW : Tendsto (W q) (nhdsWithin 0 (Ici 0)) (nhds (W q 0)) :=
      hcontW 0 (mem_Ici.mpr le_rfl)
    have hcwV : Tendsto V (nhdsWithin 0 (Ici 0)) (nhds (V 0)) :=
      hcontV 0 (mem_Ici.mpr le_rfl)
    have hlimW : Tendsto (fun n : ℕ => W q (1 / (n + 1))) atTop (nhds (W q 0)) :=
      hcwW.comp htend
    have hlimV : Tendsto (fun n : ℕ => V (1 / (n + 1))) atTop (nhds (V 0)) :=
      hcwV.comp htend
    have heq : (fun n : ℕ => W q (1 / (n + 1))) = (fun n : ℕ => V (1 / (n + 1))) := by
      funext n
      exact hEqIoi _ (by positivity)
    rw [heq] at hlimW
    exact tendsto_nhds_unique hlimW hlimV
  have hWV : W q = V := by
    funext y
    rcases lt_trichotomy y 0 with h | h | h
    · rw [hnegW y h, hVneg y h]
    · subst h; exact hEq0
    · exact hEqIoi y h
  rw [hWV]
  exact hV_of_nonneg x hx
