-- Prove2me | solution 1 for Kyprianou.Ch08.StageB.weightedAntitoneCausalKernelBoundedVariationV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-05T12:08:29.122451+00:00
-- url     : https://prove2.me/submissions/873b1343-6d9c-491e-b94c-342f544e4c7d

import Mathlib.Topology.EMetricSpace.BoundedVariation
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open MeasureTheory Filter Set
open scoped ENNReal
set_option autoImplicit false

theorem solution (K : ℝ → ℝ) (hI : Integrable K volume)
    (hp : ∀ x, 0 ≤ K x) (hz : ∀ x, x ≤ 0 → K x = 0)
    (hAnti : AntitoneOn K (Ioi (0 : ℝ))) :
    BoundedVariationOn (fun x : ℝ => x * K x) univ := by
  let A := fun x : ℝ => ∫ t in Ioc (0 : ℝ) x, K t
  let B := fun x : ℝ => A x - x * K x
  let M := ∫ t : ℝ, K t
  have hAmono : Monotone A := by
    intro x y hxy
    exact setIntegral_mono_set hI.integrableOn (ae_of_all _ hp)
      (Eventually.of_forall (fun t ht => ⟨ht.1, ht.2.trans hxy⟩))
  have hA0 (x : ℝ) (hx : x ≤ 0) : A x = 0 := by simp [A, Ioc_eq_empty_of_le hx]
  have hA_non (x : ℝ) : 0 ≤ A x := integral_nonneg hp
  have hA_le (x : ℝ) : A x ≤ M :=
    setIntegral_le_integral hI (ae_of_all _ hp)
  have hLow (x y : ℝ) (hx : 0 ≤ x) (hxy : x ≤ y) :
      (y - x) * K y ≤ A y - A x := by
    have hstep : A x + (∫ t in Ioc x y, K t) = A y := by
      have h := intervalIntegral.integral_add_adjacent_intervals
        (hI.intervalIntegrable (μ := volume) (a := (0 : ℝ)) (b := x))
        (hI.intervalIntegrable (μ := volume) (a := x) (b := y))
      simpa [A, intervalIntegral.integral_of_le hx, intervalIntegral.integral_of_le hxy,
        intervalIntegral.integral_of_le (hx.trans hxy)] using h
    have hcon : (∫ _ in Ioc x y, K y) ≤ ∫ t in Ioc x y, K t := by
      have hConst : IntegrableOn (fun _ : ℝ => K y) (Ioc x y) volume :=
        integrableOn_const (C := K y) measure_Ioc_lt_top.ne
      apply setIntegral_mono_on hConst hI.integrableOn measurableSet_Ioc
      intro t ht
      have ht0 : 0 < t := hx.trans_lt ht.1
      exact hAnti (show t ∈ Ioi (0 : ℝ) from ht0)
        (show y ∈ Ioi (0 : ℝ) from ht0.trans_le ht.2) ht.2
    rw [setIntegral_const, Real.volume_real_Ioc_of_le hxy, smul_eq_mul] at hcon
    linarith
  have hB_non (x : ℝ) : 0 ≤ B x := by
    by_cases hx : x ≤ 0
    · simp [B, hA0 x hx, hz x hx]
    · have h := hLow 0 x le_rfl (le_of_not_ge hx)
      simp only [hA0 0 le_rfl, sub_zero] at h
      exact sub_nonneg.mpr h
  have hB_le (x : ℝ) : B x ≤ M := by
    have hn : 0 ≤ x * K x := by
      by_cases hx : x ≤ 0
      · simp [hz x hx]
      · exact mul_nonneg (le_of_not_ge hx) (hp x)
    exact (sub_le_self _ hn).trans (hA_le x)
  have hBmono : Monotone B := by
    intro x y hxy
    by_cases hx : x ≤ 0
    · simpa [B, hA0 x hx, hz x hx] using hB_non y
    · have hx0 : 0 < x := lt_of_not_ge hx
      have hdiff := hLow x y hx0.le hxy
      have hanti := hAnti (show x ∈ Ioi (0 : ℝ) from hx0)
        (show y ∈ Ioi (0 : ℝ) from hx0.trans_le hxy) hxy
      have hmul := mul_le_mul_of_nonneg_left hanti hx0.le
      dsimp [B]
      nlinarith
  have hAV : BoundedVariationOn A (univ : Set ℝ) :=
    hAmono.monotoneOn univ |>.boundedVariationOn (fun x _ => by
      rw [abs_of_nonneg (hA_non x)]
      exact hA_le x)
  have hBV : BoundedVariationOn B (univ : Set ℝ) :=
    (hBmono.monotoneOn univ).boundedVariationOn (fun x _ => by
      rw [abs_of_nonneg (hB_non x)]
      exact hB_le x)
  have hbound : eVariationOn (fun x : ℝ => x * K x) univ ≤
      eVariationOn A univ + eVariationOn B univ := by
    apply iSup_le
    rintro ⟨n, u, hu, hU⟩
    calc
      _ ≤ ∑ i ∈ Finset.range n,
          (edist (A (u (i+1))) (A (u i)) + edist (B (u (i+1))) (B (u i))) := by
        apply Finset.sum_le_sum
        intro i hi
        have hout (z : ℝ) : z * K z = A z - B z := by dsimp [B]; ring
        simp_rw [hout, edist_dist, Real.dist_eq, ← ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _)]
        apply ENNReal.ofReal_le_ofReal
        rw [show A (u (i+1)) - B (u (i+1)) - (A (u i)-B (u i)) =
          (A (u (i+1))-A (u i)) - (B (u (i+1))-B (u i)) by ring]
        exact abs_sub _ _
      _ ≤ _ := by
        rw [Finset.sum_add_distrib]
        exact add_le_add (eVariationOn.sum_le hu hU) (eVariationOn.sum_le hu hU)
  exact (lt_of_le_of_lt hbound (ENNReal.add_lt_top.mpr ⟨hAV.lt_top, hBV.lt_top⟩)).ne


