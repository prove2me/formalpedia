-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.I2.rsm_ball_mass
-- status  : ACCEPTED   (prove)
-- author  : @martelus trismortuus
-- created : 2026-12-02T02:12:05.984154+00:00
-- url     : https://prove2.me/submissions/a2a817ea-d026-44da-887c-4bfe3c976c78

import Definitions.hex_05.hex_23.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_RSubMean
import Mathlib
import Mathlib.Tactic
set_option maxHeartbeats 1000000

section
open MeasureTheory Set in
theorem aux_gam (k : ℕ) :
    IntegrableOn (fun y : ℝ => y ^ k * Real.exp (-y ^ 2)) (Ioi 0) ∧
    ∫ y in Ioi (0:ℝ), y ^ k * Real.exp (-y ^ 2) = (1/2) * Real.Gamma (((k:ℝ)+1)/2) := by
  have hk : (-1:ℝ) < (k:ℝ) := by
    have : (0:ℝ) ≤ k := Nat.cast_nonneg k
    linarith
  have h1 := integral_rpow_mul_exp_neg_rpow (p := 2) (q := (k:ℝ)) two_pos hk
  have h2 := integrableOn_rpow_mul_exp_neg_rpow (p := 2) (s := (k:ℝ)) hk two_pos
  simp only [Real.rpow_natCast, Real.rpow_two] at h1 h2
  exact ⟨h2, by rw [h1]⟩

open MeasureTheory Set in
theorem aux_tail (N : ℕ) (hN : 1 ≤ N) :
    ∫ y in Ioi (0 : ℝ), y ^ (2 * N - 1) *
        (Set.indicator (Ioi (Real.sqrt (2 * N))) (fun y => Real.exp (-y ^ 2)) y)
      ≤ (1 / 2) * ∫ y in Ioi (0 : ℝ), y ^ (2 * N - 1) * Real.exp (-y ^ 2) := by
  have hN' : (0:ℝ) < N := by exact_mod_cast hN
  have h2N : 2 * N - 1 + 2 = 2 * N + 1 := by omega
  obtain ⟨hi1, hA⟩ := aux_gam (2 * N - 1)
  obtain ⟨hi3, hB⟩ := aux_gam (2 * N + 1)
  have hc1 : (((2 * N - 1 : ℕ) : ℝ) + 1) / 2 = N := by
    rw [Nat.cast_sub (by omega)]; push_cast; ring
  have hc3 : (((2 * N + 1 : ℕ) : ℝ) + 1) / 2 = (N : ℝ) + 1 := by
    push_cast; ring
  rw [hc1] at hA
  rw [hc3, Real.Gamma_add_one hN'.ne'] at hB
  have hBA : ∫ y in Ioi (0:ℝ), y ^ (2 * N + 1) * Real.exp (-y ^ 2) =
      N * ∫ y in Ioi (0:ℝ), y ^ (2 * N - 1) * Real.exp (-y ^ 2) := by
    rw [hA, hB]; ring
  have hgi : IntegrableOn (fun y : ℝ => y ^ (2 * N + 1) * Real.exp (-y ^ 2) / (2 * N)) (Ioi 0) :=
    hi3.div_const _
  have hle : ∫ y in Ioi (0 : ℝ), y ^ (2 * N - 1) *
        (Set.indicator (Ioi (Real.sqrt (2 * N))) (fun y => Real.exp (-y ^ 2)) y) ≤
      ∫ y in Ioi (0:ℝ), y ^ (2 * N + 1) * Real.exp (-y ^ 2) / (2 * N) := by
    refine integral_mono_of_nonneg ?_ hgi ?_
    · refine (ae_restrict_iff' measurableSet_Ioi).mpr (Filter.Eventually.of_forall (fun y hy => ?_))
      have hy0 : 0 < y := hy
      simp only [Pi.zero_apply]
      by_cases hm : y ∈ Ioi (Real.sqrt (2 * N))
      · rw [Set.indicator_of_mem hm]; positivity
      · rw [Set.indicator_of_notMem hm]; simp
    · refine (ae_restrict_iff' measurableSet_Ioi).mpr (Filter.Eventually.of_forall (fun y hy => ?_))
      have hy0 : 0 < y := hy
      dsimp only
      by_cases hm : y ∈ Ioi (Real.sqrt (2 * N))
      · rw [Set.indicator_of_mem hm]
        have hy2 : 2 * (N:ℝ) ≤ y ^ 2 := by
          have h1 : Real.sqrt (2 * N) < y := hm
          have h2 : (Real.sqrt (2 * N)) ^ 2 = 2 * N := Real.sq_sqrt (by positivity)
          nlinarith [Real.sqrt_nonneg (2 * (N:ℝ))]
        have hpow : y ^ (2 * N + 1) = y ^ (2 * N - 1) * y ^ 2 := by
          rw [← pow_add, h2N]
        rw [hpow, le_div_iff₀ (by positivity)]
        have hE : 0 < Real.exp (-y ^ 2) := Real.exp_pos _
        have hp : 0 < y ^ (2 * N - 1) := by positivity
        nlinarith [mul_pos hp hE]
      · rw [Set.indicator_of_notMem hm]
        simp only [mul_zero]
        positivity
  have hint : ∫ y in Ioi (0:ℝ), y ^ (2 * N + 1) * Real.exp (-y ^ 2) / (2 * N) =
      (1 / 2) * ∫ y in Ioi (0:ℝ), y ^ (2 * N - 1) * Real.exp (-y ^ 2) := by
    rw [integral_div, hBA]
    field_simp
  linarith

open MeasureTheory Set Metric in
theorem aux_ball (N : ℕ) :
    Real.pi ^ N / 2 ≤ ∫ z in closedBall (0 : EuclideanSpace ℂ (Fin N)) (Real.sqrt (2 * N)), Real.exp (-‖z‖ ^ 2) := by
  classical
  have hD : Module.finrank ℝ (EuclideanSpace ℂ (Fin N)) = 2 * N := by
    first | rw [Module.finrank_real_of_complex, finrank_euclideanSpace] | rw [finrank_real_of_complex, finrank_euclideanSpace]
    simp
  have htot := GaussianFourier.integral_rexp_neg_mul_sq_norm (V := EuclideanSpace ℂ (Fin N)) (b := 1) one_pos
  rw [hD] at htot
  have htot' : ∫ v : EuclideanSpace ℂ (Fin N), Real.exp (-‖v‖ ^ 2) = Real.pi ^ N := by
    have : (Real.pi / 1) ^ (((2 * N : ℕ) : ℝ) / 2) = Real.pi ^ N := by
      rw [div_one]
      have : (((2 * N : ℕ) : ℝ) / 2) = (N : ℝ) := by push_cast; ring
      rw [this, Real.rpow_natCast]
    simpa [neg_one_mul, this] using htot
  rcases Nat.eq_zero_or_pos N with h0 | hpos
  · subst h0
    have hsub : Subsingleton (EuclideanSpace ℂ (Fin 0)) := Module.finrank_zero_iff.mp (by simpa using hD)
    have hball : closedBall (0 : EuclideanSpace ℂ (Fin 0)) (Real.sqrt (2 * ((0:ℕ):ℝ))) = Set.univ := by
      refine Set.eq_univ_of_forall (fun z => ?_)
      rw [mem_closedBall_zero_iff, Subsingleton.elim z 0]
      simp
    rw [hball, Measure.restrict_univ, htot']
    norm_num
  · haveI : Nontrivial (EuclideanSpace ℂ (Fin N)) := by
      have : 0 < Module.finrank ℝ (EuclideanSpace ℂ (Fin N)) := by rw [hD]; omega
      exact Module.nontrivial_of_finrank_pos this
    set R : ℝ := Real.sqrt (2 * N) with hR
    set K : ℝ := ((2 * N : ℕ) : ℝ) * (volume : Measure (EuclideanSpace ℂ (Fin N))).real (ball 0 1) with hK
    have hK0 : 0 ≤ K := by positivity
    obtain ⟨hi1, hA⟩ := aux_gam (2 * N - 1)
    set A : ℝ := ∫ y in Ioi (0:ℝ), y ^ (2 * N - 1) * Real.exp (-y ^ 2) with hAdef
    have htotal : ∫ v : EuclideanSpace ℂ (Fin N), Real.exp (-‖v‖ ^ 2) = K * A := by
      rw [integral_fun_norm_addHaar volume (fun r : ℝ => Real.exp (-r ^ 2)), hD]
      simp [hK, hAdef, nsmul_eq_mul, smul_eq_mul, mul_assoc]
    have hball : ∫ z in closedBall (0 : EuclideanSpace ℂ (Fin N)) R, Real.exp (-‖z‖ ^ 2) =
        K * (A - ∫ y in Ioi (0 : ℝ), y ^ (2 * N - 1) * (Set.indicator (Ioi R) (fun y => Real.exp (-y ^ 2)) y)) := by
      have h1 : ∫ z in closedBall (0 : EuclideanSpace ℂ (Fin N)) R, Real.exp (-‖z‖ ^ 2) =
          ∫ z : EuclideanSpace ℂ (Fin N), (Set.Iic R).indicator (fun r : ℝ => Real.exp (-r ^ 2)) ‖z‖ := by
        rw [← integral_indicator measurableSet_closedBall]
        refine integral_congr_ae (Filter.Eventually.of_forall (fun z => ?_))
        simp only [Set.indicator_apply, mem_closedBall_zero_iff, Set.mem_Iic]
      rw [h1, integral_fun_norm_addHaar volume (fun r : ℝ => (Set.Iic R).indicator (fun r : ℝ => Real.exp (-r ^ 2)) r), hD]
      have hsplit : ∫ y in Ioi (0:ℝ), y ^ (2 * N - 1) • (Set.Iic R).indicator (fun r : ℝ => Real.exp (-r ^ 2)) y =
          A - ∫ y in Ioi (0 : ℝ), y ^ (2 * N - 1) * (Set.indicator (Ioi R) (fun y => Real.exp (-y ^ 2)) y) := by
        have hTi : IntegrableOn (fun y : ℝ => y ^ (2 * N - 1) * (Set.indicator (Ioi R) (fun y => Real.exp (-y ^ 2)) y)) (Ioi 0) := by
          have := hi1.indicator (measurableSet_Ioi (a := R))
          refine this.congr_fun (fun y _ => ?_) measurableSet_Ioi
          by_cases hy : y ∈ Ioi R
          · simp [Set.indicator_of_mem hy]
          · simp [Set.indicator_of_notMem hy]
        rw [hAdef, ← integral_sub hi1 hTi]
        refine setIntegral_congr_fun measurableSet_Ioi (fun y _ => ?_)
        by_cases hy : y ≤ R
        · have hy' : y ∉ Ioi R := by simpa using hy
          simp [Set.indicator_of_mem (show y ∈ Iic R from hy), Set.indicator_of_notMem hy']
        · have hy' : y ∈ Ioi R := by simpa using hy
          have hy'' : y ∉ Iic R := by simpa using hy
          simp [Set.indicator_of_mem hy', Set.indicator_of_notMem hy'']
      rw [hsplit]
      simp [hK, nsmul_eq_mul, smul_eq_mul, mul_assoc]
    have htail := aux_tail N hpos
    rw [hball]
    have hAK : K * A = Real.pi ^ N := by rw [← htotal, htot']
    nlinarith [mul_nonneg hK0 (sub_nonneg.mpr htail)]
end

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.I2
open MeasureTheory Metric Set
theorem _root_.solution (N : ℕ) :
    Real.pi ^ N / 2 ≤
      ∫ z in closedBall (0 : EuclideanSpace ℂ (Fin N)) (Real.sqrt (2 * N)), Real.exp (-‖z‖ ^ 2)  := by
  exact aux_ball N

