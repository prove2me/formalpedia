-- Prove2me | solution 1 for QVolTransducer.lemma_9_8
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T21:18:22.191743+00:00
-- url     : https://prove2.me/submissions/945e8d86-ac8b-4257-a7cb-7193a362cd62

import Mathlib
import Definitions.hex_d2.hex_48.Def_QVolTransducer_partitionFn

set_option autoImplicit false
set_option linter.all false

open QVolTransducer
open MeasureTheory

namespace L98

variable {d : ℕ}

lemma integrableOn_exp (K : Set (EuclideanSpace ℝ (Fin d))) (hK : IsCompact K) (β : ℝ) :
    IntegrableOn (fun x : EuclideanSpace ℝ (Fin d) => Real.exp (-β * ‖x‖ ^ 2)) K :=
  (by fun_prop : Continuous fun x : EuclideanSpace ℝ (Fin d) =>
    Real.exp (-β * ‖x‖ ^ 2)).continuousOn.integrableOn_compact hK

lemma Z_pos (K : Set (EuclideanSpace ℝ (Fin d))) (hK : IsCompact K) (ρ : ℝ) (hρ : 0 < ρ)
    (hB : Metric.closedBall 0 ρ ⊆ K) (β : ℝ) : 0 < partitionFn K β := by
  unfold partitionFn
  rw [setIntegral_pos_iff_support_of_nonneg_ae]
  · have : Function.support (fun x : EuclideanSpace ℝ (Fin d) => Real.exp (-β * ‖x‖ ^ 2)) =
        Set.univ := by
      ext x
      simp [Real.exp_ne_zero]
    rw [this, Set.univ_inter]
    exact lt_of_lt_of_le (Metric.measure_closedBall_pos volume 0 hρ) (measure_mono hB)
  · exact Filter.Eventually.of_forall (fun x => (Real.exp_pos _).le)
  · exact integrableOn_exp K hK β

lemma Z_scale (K : Set (EuclideanSpace ℝ (Fin d))) (hK : IsCompact K) (hKc : Convex ℝ K)
    (h0 : (0 : EuclideanSpace ℝ (Fin d)) ∈ K) (β β' : ℝ) (hβ' : 0 < β') (hle : β' ≤ β) :
    Real.sqrt (β' / β) ^ d * partitionFn K β' ≤ partitionFn K β := by
  have hβ : 0 < β := lt_of_lt_of_le hβ' hle
  set c := Real.sqrt (β' / β) with hc
  have hcpos : 0 < c := Real.sqrt_pos.mpr (div_pos hβ' hβ)
  have hc1 : c ≤ 1 := by
    rw [hc, Real.sqrt_le_one]
    exact (div_le_one hβ).mpr hle
  have hcsq : β * c ^ 2 = β' := by
    rw [hc, Real.sq_sqrt (div_pos hβ' hβ).le]
    field_simp
  have hKm : MeasurableSet K := hK.isClosed.measurableSet
  set f : EuclideanSpace ℝ (Fin d) → ℝ := K.indicator (fun x => Real.exp (-β * ‖x‖ ^ 2)) with hf
  have hfi : Integrable f := (integrableOn_exp K hK β).integrable_indicator hKm
  have hZβ : partitionFn K β = ∫ x, f x := by
    unfold partitionFn
    rw [hf, integral_indicator hKm]
  have hZβ' : partitionFn K β' = ∫ x, K.indicator (fun x => Real.exp (-β' * ‖x‖ ^ 2)) x := by
    unfold partitionFn
    rw [integral_indicator hKm]
  have hcomp := Measure.integral_comp_smul volume f c
  rw [finrank_euclideanSpace_fin] at hcomp
  have habs : |(c ^ d)⁻¹| = (c ^ d)⁻¹ := abs_of_pos (inv_pos.mpr (pow_pos hcpos d))
  rw [habs, smul_eq_mul] at hcomp
  have hmono : ∫ x, K.indicator (fun x => Real.exp (-β' * ‖x‖ ^ 2)) x ≤ ∫ x, f (c • x) := by
    apply integral_mono ((integrableOn_exp K hK β').integrable_indicator hKm)
      (hfi.comp_smul hcpos.ne')
    intro y
    by_cases hy : y ∈ K
    · have hcy : c • y ∈ K := hKc.smul_mem_of_zero_mem h0 hy ⟨hcpos.le, hc1⟩
      simp only [hf, Set.indicator_of_mem hy, Set.indicator_of_mem hcy]
      apply le_of_eq
      congr 1
      rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, ← hcsq]
      ring
    · simp only [Set.indicator_of_notMem hy]
      exact Set.indicator_nonneg (fun _ _ => (Real.exp_pos _).le) _
  rw [hZβ, hZβ']
  calc c ^ d * ∫ x, K.indicator (fun x => Real.exp (-β' * ‖x‖ ^ 2)) x
      ≤ c ^ d * ∫ x, f (c • x) := mul_le_mul_of_nonneg_left hmono (pow_nonneg hcpos.le d)
    _ = ∫ x, f x := by
        rw [hcomp]
        field_simp

lemma tv_eq (K : Set (EuclideanSpace ℝ (Fin d))) (hK : IsCompact K) (B : Set (EuclideanSpace ℝ (Fin d)))
    (hBm : MeasurableSet B) (β : ℝ) (hZ : 0 < partitionFn K β) (hZ' : 0 < partitionFn (K ∩ B) β) :
    (1 / 2) * ∫ x, |gibbsDensity (K ∩ B) β x - gibbsDensity K β x| =
      1 - partitionFn (K ∩ B) β / partitionFn K β := by
  have hKm : MeasurableSet K := hK.isClosed.measurableSet
  set Z := partitionFn K β with hZdef
  set Z' := partitionFn (K ∩ B) β with hZ'def
  have hle : Z' ≤ Z := by
    rw [hZdef, hZ'def]
    unfold partitionFn
    exact setIntegral_mono_set (integrableOn_exp K hK β)
      (Filter.Eventually.of_forall (fun x => (Real.exp_pos _).le))
      (Filter.Eventually.of_forall Set.inter_subset_left)
  have hpt : ∀ x, |gibbsDensity (K ∩ B) β x - gibbsDensity K β x| =
      K.indicator (fun y => Real.exp (-β * ‖y‖ ^ 2)) x / Z +
        (K ∩ B).indicator (fun y => Real.exp (-β * ‖y‖ ^ 2)) x * (1 / Z' - 2 / Z) := by
    intro x
    unfold gibbsDensity
    rw [← hZdef, ← hZ'def]
    have hex : 0 < Real.exp (-β * ‖x‖ ^ 2) := Real.exp_pos _
    by_cases hx : x ∈ K
    · by_cases hxB : x ∈ B
      · have hxKB : x ∈ K ∩ B := ⟨hx, hxB⟩
        rw [Set.indicator_of_mem hxKB, Set.indicator_of_mem hx]
        have h1 : Real.exp (-β * ‖x‖ ^ 2) / Z ≤ Real.exp (-β * ‖x‖ ^ 2) / Z' :=
          div_le_div_of_nonneg_left hex.le hZ' hle
        rw [abs_of_nonneg (by linarith)]
        field_simp
        ring
      · have hxKB : x ∉ K ∩ B := fun h => hxB h.2
        rw [Set.indicator_of_notMem hxKB, Set.indicator_of_mem hx]
        rw [zero_div, zero_sub, abs_neg, abs_of_pos (div_pos hex hZ)]
        ring
    · have hxKB : x ∉ K ∩ B := fun h => hx h.1
      rw [Set.indicator_of_notMem hxKB, Set.indicator_of_notMem hx]
      simp
  have hi1 : Integrable (K.indicator (fun y : EuclideanSpace ℝ (Fin d) => Real.exp (-β * ‖y‖ ^ 2))) :=
    (integrableOn_exp K hK β).integrable_indicator hKm
  have hi2 : Integrable ((K ∩ B).indicator (fun y : EuclideanSpace ℝ (Fin d) => Real.exp (-β * ‖y‖ ^ 2))) :=
    ((integrableOn_exp K hK β).mono_set Set.inter_subset_left).integrable_indicator (hKm.inter hBm)
  have hint : ∫ x, |gibbsDensity (K ∩ B) β x - gibbsDensity K β x| = 2 - 2 * (Z' / Z) := by
    simp_rw [hpt]
    rw [integral_add (hi1.div_const Z) (hi2.mul_const _), integral_div, integral_mul_const,
      integral_indicator hKm, integral_indicator (hKm.inter hBm)]
    have e1 : ∫ x in K, Real.exp (-β * ‖x‖ ^ 2) = Z := rfl
    have e2 : ∫ x in K ∩ B, Real.exp (-β * ‖x‖ ^ 2) = Z' := rfl
    rw [e1, e2]
    field_simp
    ring
  rw [hint]
  ring

lemma tail_le (K : Set (EuclideanSpace ℝ (Fin d))) (hK : IsCompact K) (β θ r : ℝ) (hθ : 0 ≤ θ)
    (hr : 0 ≤ r) :
    partitionFn K β - partitionFn (K ∩ Metric.closedBall 0 r) β ≤
      Real.exp (-θ * r ^ 2) * partitionFn K (β - θ) := by
  have hKm : MeasurableSet K := hK.isClosed.measurableSet
  have hBm : MeasurableSet (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) r) :=
    Metric.isClosed_closedBall.measurableSet
  have hsplit := integral_inter_add_diff (μ := volume) hBm (integrableOn_exp K hK β)
  unfold partitionFn
  rw [← hsplit, add_sub_cancel_left]
  have hmono : ∫ x in K \ Metric.closedBall 0 r, Real.exp (-β * ‖x‖ ^ 2) ≤
      ∫ x in K \ Metric.closedBall 0 r, Real.exp (-θ * r ^ 2) * Real.exp (-(β - θ) * ‖x‖ ^ 2) := by
    apply setIntegral_mono_on ((integrableOn_exp K hK β).mono_set Set.diff_subset)
      (((integrableOn_exp K hK (β - θ)).mono_set Set.diff_subset).const_mul _)
      (hKm.diff hBm)
    intro x hx
    have hxr : r < ‖x‖ := by
      have := hx.2
      simp only [Metric.mem_closedBall, dist_zero_right, not_le] at this
      exact this
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have hr2 : r ^ 2 ≤ ‖x‖ ^ 2 := pow_le_pow_left₀ hr hxr.le 2
    nlinarith
  have hmono2 : ∫ x in K \ Metric.closedBall 0 r, Real.exp (-θ * r ^ 2) * Real.exp (-(β - θ) * ‖x‖ ^ 2) ≤
      Real.exp (-θ * r ^ 2) * ∫ x in K, Real.exp (-(β - θ) * ‖x‖ ^ 2) := by
    rw [integral_const_mul]
    apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
    exact setIntegral_mono_set (integrableOn_exp K hK (β - θ))
      (Filter.Eventually.of_forall (fun x => (Real.exp_pos _).le))
      (Filter.Eventually.of_forall Set.diff_subset)
  linarith

lemma real_ineq (a t x : ℝ) (ha : 0 < a) (ht : 0 < t) (hx : 2 * a + 3 / 2 * t ≤ x) :
    -x + a + a * Real.log (x / a) ≤ -t := by
  set u := t / a with hu
  have hu0 : 0 < u := div_pos ht ha
  set y0 := 2 + 3 / 2 * u with hy0
  have hy0pos : 2 ≤ y0 := by rw [hy0]; linarith
  have hxa : y0 ≤ x / a := by
    rw [hy0, hu, le_div_iff₀ ha]
    have : (2 + 3 / 2 * (t / a)) * a = 2 * a + 3 / 2 * t := by field_simp
    linarith
  have hlog1 : Real.log (x / a) ≤ Real.log y0 + (x / a - y0) := by
    have hpos : 0 < x / a := lt_of_lt_of_le (by linarith) hxa
    have hy0p : 0 < y0 := by linarith
    have h := Real.log_le_sub_one_of_pos (div_pos hpos hy0p)
    rw [Real.log_div hpos.ne' hy0p.ne'] at h
    have : x / a / y0 - 1 ≤ x / a - y0 := by
      rw [div_sub_one hy0p.ne', div_le_iff₀ hy0p]
      nlinarith
    linarith
  have hlog2 : Real.log y0 ≤ 1 + u / 2 := by
    rw [Real.log_le_iff_le_exp (by linarith)]
    have h1 := Real.quadratic_le_exp_of_nonneg (show 0 ≤ u / 2 by linarith)
    have h2 := Real.exp_one_gt_d9
    rw [Real.exp_add]
    have h3 : 0 ≤ Real.exp (u / 2) := (Real.exp_pos _).le
    rw [hy0]
    nlinarith [sq_nonneg (u - 1 / 4)]
  have hx' : x = a * (x / a) := by field_simp
  have key : a * (x / a) - a - a * Real.log (x / a) ≥ t := by
    have : a * Real.log (x / a) ≤ a * (Real.log y0 + (x / a - y0)) :=
      mul_le_mul_of_nonneg_left hlog1 ha.le
    have h2 : a * Real.log y0 ≤ a * (1 + u / 2) := mul_le_mul_of_nonneg_left hlog2 ha.le
    have hau : a * u = t := by rw [hu]; field_simp
    rw [hy0] at this
    nlinarith
  linarith

end L98

theorem solution (d : ℕ) (K : Set (EuclideanSpace ℝ (Fin d))) (β t r : ℝ) (hd : 1 ≤ d)
    (hK : IsCompact K) (hKc : Convex ℝ K) (hBK : Metric.closedBall 0 1 ⊆ K) (hβ : 0 ≤ β)
    (ht : 0 < t) (hr : 0 < r) (hrt : 2 * (d : ℝ) + 3 * t ≤ 2 * β * r ^ 2) :
    (1 / 2) * ∫ x, |gibbsDensity (K ∩ Metric.closedBall 0 r) β x - gibbsDensity K β x| ≤
      Real.exp (-t) := by

  set a : ℝ := (d : ℝ) / 2 with ha_def
  have ha : 0 < a := by
    rw [ha_def]
    have : (1 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  set x : ℝ := β * r ^ 2 with hx_def
  have hx : 2 * a + 3 / 2 * t ≤ x := by
    rw [ha_def, hx_def]
    linarith
  have hr2 : 0 < r ^ 2 := by positivity
  have hxpos : 0 < x := by linarith
  have hβpos : 0 < β := by
    by_contra h
    push Not at h
    have : β * r ^ 2 ≤ 0 := mul_nonpos_of_nonpos_of_nonneg h hr2.le
    linarith
  have hKm : MeasurableSet K := hK.isClosed.measurableSet
  have hBm : MeasurableSet (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) r) :=
    Metric.isClosed_closedBall.measurableSet
  have hZ : 0 < partitionFn K β := L98.Z_pos K hK 1 one_pos hBK β
  have hZ' : 0 < partitionFn (K ∩ Metric.closedBall 0 r) β := by
    apply L98.Z_pos _ (hK.inter_right Metric.isClosed_closedBall) (min 1 r) (lt_min one_pos hr)
    intro y hy
    rw [Metric.mem_closedBall] at hy
    exact ⟨hBK (Metric.mem_closedBall.mpr (le_trans hy (min_le_left _ _))),
      Metric.mem_closedBall.mpr (le_trans hy (min_le_right _ _))⟩
  rw [L98.tv_eq K hK _ hBm β hZ hZ']
  set θ : ℝ := β - a / r ^ 2 with hθ_def
  have hθ : 0 ≤ θ := by
    rw [hθ_def, sub_nonneg, div_le_iff₀ hr2]
    rw [hx_def] at hx
    linarith
  have hβθ : β - θ = a / r ^ 2 := by rw [hθ_def]; ring
  have hβθpos : 0 < β - θ := by rw [hβθ]; positivity
  have htail := L98.tail_le K hK β θ r hθ hr.le
  have h0K : (0 : EuclideanSpace ℝ (Fin d)) ∈ K := hBK (Metric.mem_closedBall_self zero_le_one)
  have hscale := L98.Z_scale K hK hKc h0K β (β - θ) hβθpos (by linarith)
  set c := Real.sqrt ((β - θ) / β) with hc_def
  have hcpos : 0 < c := Real.sqrt_pos.mpr (div_pos hβθpos hβpos)
  have hcd : 0 < c ^ d := pow_pos hcpos d
  -- the probability bound
  have hP : 1 - partitionFn (K ∩ Metric.closedBall 0 r) β / partitionFn K β ≤
      Real.exp (-θ * r ^ 2) / c ^ d := by
    have h1 : 1 - partitionFn (K ∩ Metric.closedBall 0 r) β / partitionFn K β =
        (partitionFn K β - partitionFn (K ∩ Metric.closedBall 0 r) β) / partitionFn K β := by
      field_simp
    rw [h1, div_le_div_iff₀ hZ hcd]
    calc (partitionFn K β - partitionFn (K ∩ Metric.closedBall 0 r) β) * c ^ d
        ≤ Real.exp (-θ * r ^ 2) * partitionFn K (β - θ) * c ^ d :=
          mul_le_mul_of_nonneg_right htail hcd.le
      _ = Real.exp (-θ * r ^ 2) * (c ^ d * partitionFn K (β - θ)) := by ring
      _ ≤ Real.exp (-θ * r ^ 2) * partitionFn K β :=
          mul_le_mul_of_nonneg_left hscale (Real.exp_pos _).le
  refine le_trans hP ?_
  -- evaluate the bound
  have hθr : θ * r ^ 2 = x - a := by
    rw [hθ_def, hx_def]
    field_simp
  have hratio : (β - θ) / β = a / x := by
    rw [hβθ, hx_def]
    field_simp
  have hcd' : c ^ d = Real.exp (-(a * Real.log (x / a))) := by
    rw [hc_def, hratio]
    have hpos : 0 < a / x := div_pos ha hxpos
    rw [← Real.exp_log (Real.sqrt_pos.mpr hpos), ← Real.exp_nat_mul, Real.log_sqrt hpos.le]
    congr 1
    rw [Real.log_div ha.ne' hxpos.ne', Real.log_div hxpos.ne' ha.ne', ha_def]
    ring
  rw [hcd', ← Real.exp_sub, neg_mul, hθr]
  apply Real.exp_le_exp.mpr
  have := L98.real_ineq a t x ha ht hx
  linarith
