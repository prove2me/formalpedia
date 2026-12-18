-- Prove2me | solution 1 for QVolTransducer.lemma_10_4
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T20:34:33.392489+00:00
-- url     : https://prove2.me/submissions/f5eab71d-eec2-44d2-81d5-66e27b8bd843

import Mathlib
import Definitions.hex_d2.hex_48.Def_QVolTransducer_partitionFn

set_option autoImplicit false

open QVolTransducer MeasureTheory

namespace L104

variable {d : ℕ}

/-- The moments `G_k(t) = ∫_K ‖x‖^{2k} e^{-t‖x‖²} dx`. -/
noncomputable def G (K : Set (EuclideanSpace ℝ (Fin d))) (k : ℕ) (t : ℝ) : ℝ :=
  ∫ x in K, ‖x‖ ^ (2 * k) * Real.exp (-t * ‖x‖ ^ 2)

lemma integrableOn_of_cont {K : Set (EuclideanSpace ℝ (Fin d))} (hK : IsCompact K)
    (g : EuclideanSpace ℝ (Fin d) → ℝ) (hg : Continuous g) : IntegrableOn g K :=
  hg.continuousOn.integrableOn_compact hK

lemma hasDerivAt_G {K : Set (EuclideanSpace ℝ (Fin d))} (hK : IsCompact K) {R : ℝ}
    (hKR : K ⊆ Metric.closedBall 0 R) (k : ℕ) (t₀ : ℝ) :
    HasDerivAt (G K k) (-G K (k + 1) t₀) t₀ := by
  have hmeas : MeasurableSet K := hK.measurableSet
  haveI : IsFiniteMeasure (volume.restrict K) := by
    rw [isFiniteMeasure_restrict]
    exact hK.measure_lt_top.ne
  set C : ℝ := R ^ (2 * k + 2) * Real.exp ((|t₀| + 1) * R ^ 2) with hC
  have key := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume.restrict K)
    (F := fun t x => ‖x‖ ^ (2 * k) * Real.exp (-t * ‖x‖ ^ 2))
    (x₀ := t₀) (bound := fun _ => C) (Metric.ball_mem_nhds t₀ one_pos)
    (Filter.Eventually.of_forall (fun t => (Continuous.aestronglyMeasurable (by fun_prop))))
    (integrableOn_of_cont hK _ (by fun_prop))
    (F' := fun t x => -(‖x‖ ^ (2 * (k + 1)) * Real.exp (-t * ‖x‖ ^ 2)))
    (Continuous.aestronglyMeasurable (by fun_prop)) ?_ (integrable_const C) ?_
  · have h2 := key.2
    simp only [G]
    rw [show -(∫ x in K, ‖x‖ ^ (2 * (k + 1)) * Real.exp (-t₀ * ‖x‖ ^ 2)) =
        ∫ x in K, -(‖x‖ ^ (2 * (k + 1)) * Real.exp (-t₀ * ‖x‖ ^ 2)) from (integral_neg _).symm]
    exact h2
  · rw [ae_restrict_iff' hmeas]
    refine Filter.Eventually.of_forall (fun x hx t ht => ?_)
    have hxR : ‖x‖ ≤ R := by
      have := hKR hx
      rwa [Metric.mem_closedBall, dist_zero_right] at this
    have ht' : |t| ≤ |t₀| + 1 := by
      rw [Metric.mem_ball, Real.dist_eq] at ht
      have := abs_sub_abs_le_abs_sub t t₀
      linarith
    have hR0 : 0 ≤ R := le_trans (norm_nonneg _) hxR
    rw [norm_neg, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    have h1 : ‖x‖ ^ (2 * (k + 1)) ≤ R ^ (2 * k + 2) := by
      rw [show 2 * (k + 1) = 2 * k + 2 by ring]
      exact pow_le_pow_left₀ (norm_nonneg _) hxR _
    have h2 : Real.exp (-t * ‖x‖ ^ 2) ≤ Real.exp ((|t₀| + 1) * R ^ 2) := by
      apply Real.exp_le_exp.mpr
      have hx2 : ‖x‖ ^ 2 ≤ R ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hxR 2
      have : -t * ‖x‖ ^ 2 ≤ |t| * ‖x‖ ^ 2 := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        exact neg_le_abs t
      calc -t * ‖x‖ ^ 2 ≤ |t| * ‖x‖ ^ 2 := this
        _ ≤ (|t₀| + 1) * R ^ 2 := mul_le_mul ht' hx2 (by positivity) (by positivity)
    exact mul_le_mul h1 h2 (by positivity) (pow_nonneg hR0 _)
  · refine Filter.Eventually.of_forall (fun x t _ => ?_)
    have h1 : HasDerivAt (fun s : ℝ => -s * ‖x‖ ^ 2) (-‖x‖ ^ 2) t := by
      have := ((hasDerivAt_id t).neg).mul_const (‖x‖ ^ 2)
      exact this.congr_deriv (by ring)
    have h2 := (h1.exp).const_mul (‖x‖ ^ (2 * k))
    refine h2.congr_deriv ?_
    rw [show 2 * (k + 1) = 2 * k + 2 by ring, pow_add]
    ring

lemma G_zero (K : Set (EuclideanSpace ℝ (Fin d))) (t : ℝ) : G K 0 t = partitionFn K t := by
  simp [G, partitionFn]

lemma G_pos {K : Set (EuclideanSpace ℝ (Fin d))} (hK : IsCompact K)
    (hBK : Metric.closedBall 0 1 ⊆ K) (t : ℝ) : 0 < G K 0 t := by
  rw [G_zero]
  unfold partitionFn
  haveI : NeZero (volume.restrict K) := by
    constructor
    rw [Ne, Measure.restrict_eq_zero]
    intro h
    have h1 : volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1) = 0 :=
      measure_mono_null hBK h
    exact (Metric.measure_closedBall_pos volume (0 : EuclideanSpace ℝ (Fin d)) one_pos).ne' h1
  exact integral_exp_pos (integrableOn_of_cont hK _ (by fun_prop))

lemma gibbsVar_eq {K : Set (EuclideanSpace ℝ (Fin d))} (hK : IsCompact K) (t : ℝ)
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (hf : Continuous f) (hZ : partitionFn K t ≠ 0) :
    gibbsVar K t f = (∫ x in K, f x ^ 2 * Real.exp (-t * ‖x‖ ^ 2)) / partitionFn K t -
      gibbsMean K t f ^ 2 := by
  have i1 : IntegrableOn (fun x => f x ^ 2 * Real.exp (-t * ‖x‖ ^ 2)) K :=
    integrableOn_of_cont hK _ (by fun_prop)
  have i2 : IntegrableOn (fun x => f x * Real.exp (-t * ‖x‖ ^ 2)) K :=
    integrableOn_of_cont hK _ (by fun_prop)
  have i3 : IntegrableOn (fun x => Real.exp (-t * ‖x‖ ^ 2)) K :=
    integrableOn_of_cont hK _ (by fun_prop)
  set m := gibbsMean K t f with hm
  have hm' : (∫ x in K, f x * Real.exp (-t * ‖x‖ ^ 2)) = m * partitionFn K t := by
    rw [hm, gibbsMean]
    field_simp
  unfold gibbsVar
  rw [← hm]
  unfold gibbsMean
  have e : (fun x => (f x - m) ^ 2 * Real.exp (-t * ‖x‖ ^ 2)) =
      fun x => (f x ^ 2 * Real.exp (-t * ‖x‖ ^ 2) - (2 * m) * (f x * Real.exp (-t * ‖x‖ ^ 2))) +
        m ^ 2 * Real.exp (-t * ‖x‖ ^ 2) := by
    funext x
    ring
  have j1 : Integrable (fun x => f x ^ 2 * Real.exp (-t * ‖x‖ ^ 2) -
      (2 * m) * (f x * Real.exp (-t * ‖x‖ ^ 2))) (volume.restrict K) :=
    Integrable.sub i1 (Integrable.const_mul i2 _)
  have j2 : Integrable (fun x => m ^ 2 * Real.exp (-t * ‖x‖ ^ 2)) (volume.restrict K) :=
    Integrable.const_mul i3 _
  have j3 : Integrable (fun x => (2 * m) * (f x * Real.exp (-t * ‖x‖ ^ 2))) (volume.restrict K) :=
    Integrable.const_mul i2 _
  rw [e, integral_add j1 j2, integral_sub i1 j3, integral_const_mul, integral_const_mul, hm']
  have hZ' : (∫ x in K, Real.exp (-t * ‖x‖ ^ 2)) = partitionFn K t := rfl
  rw [hZ']
  field_simp
  ring

end L104

theorem solution (d : ℕ) (R : ℝ) (K : Set (EuclideanSpace ℝ (Fin d))) (β' β : ℝ)
    (hd : 1 ≤ d) (hR : 1 ≤ R) (hK : IsCompact K) (hKc : Convex ℝ K)
    (hBK : Metric.closedBall 0 1 ⊆ K) (hKR : K ⊆ Metric.closedBall 0 R) (hββ : β' < β) :
    (∃ ξ ∈ Set.Icc β' β,
      gibbsMean K β (fun x => Real.exp (-(β' - β) * ‖x‖ ^ 2)) =
          partitionFn K β' / partitionFn K β ∧
        partitionFn K β' / partitionFn K β =
          Real.exp (gibbsMean K ξ (fun x => ‖x‖ ^ 2) * (β - β'))) ∧
    (∃ ξ ∈ Set.Icc (2 * β' - β) β,
      gibbsVar K β (fun x => Real.exp (-(β' - β) * ‖x‖ ^ 2)) /
          gibbsMean K β (fun x => Real.exp (-(β' - β) * ‖x‖ ^ 2)) ^ 2 =
          partitionFn K (2 * β' - β) * partitionFn K β / partitionFn K β' ^ 2 - 1 ∧
        partitionFn K (2 * β' - β) * partitionFn K β / partitionFn K β' ^ 2 - 1 =
          Real.exp (gibbsVar K ξ (fun x => ‖x‖ ^ 2) * (β' - β) ^ 2) - 1) := by

  have hZfun : L104.G K 0 = partitionFn K := funext (L104.G_zero K)
  have hZpos : ∀ t, 0 < partitionFn K t := fun t => by
    rw [← L104.G_zero]; exact L104.G_pos hK hBK t
  have hZne : ∀ t, partitionFn K t ≠ 0 := fun t => (hZpos t).ne'
  have hdZ : ∀ t, HasDerivAt (partitionFn K) (-L104.G K 1 t) t := fun t => by
    have := L104.hasDerivAt_G hK hKR 0 t
    rwa [hZfun] at this
  set L : ℝ → ℝ := fun t => Real.log (partitionFn K t) with hL
  set L' : ℝ → ℝ := fun t => -(L104.G K 1 t / partitionFn K t) with hL'
  set L'' : ℝ → ℝ := fun t => L104.G K 2 t / partitionFn K t -
    (L104.G K 1 t / partitionFn K t) ^ 2 with hL''
  have hdL : ∀ t, HasDerivAt L (L' t) t := by
    intro t
    have := (hdZ t).log (hZne t)
    exact this.congr_deriv (by rw [hL']; ring)
  have hdL' : ∀ t, HasDerivAt L' (L'' t) t := by
    intro t
    have h1 := L104.hasDerivAt_G hK hKR 1 t
    have := (h1.div (hdZ t) (hZne t)).neg
    refine this.congr_deriv ?_
    have := hZne t
    rw [hL'']
    field_simp
    ring
  have hexpL : ∀ t, Real.exp (L t) = partitionFn K t := fun t => by
    rw [hL]; exact Real.exp_log (hZpos t)
  have hmean : ∀ t, gibbsMean K t (fun x => ‖x‖ ^ 2) = L104.G K 1 t / partitionFn K t := by
    intro t
    simp only [gibbsMean, L104.G, mul_one]
  have hvar : ∀ t, gibbsVar K t (fun x => ‖x‖ ^ 2) = L'' t := by
    intro t
    rw [L104.gibbsVar_eq hK t _ (by fun_prop) (hZne t), hmean, hL'']
    congr 2
    simp only [L104.G]
    congr 1
    funext x
    ring
  -- the mean of X
  have hmeanX : gibbsMean K β (fun x => Real.exp (-(β' - β) * ‖x‖ ^ 2)) =
      partitionFn K β' / partitionFn K β := by
    unfold gibbsMean
    congr 1
    unfold partitionFn
    congr 1
    funext x
    rw [← Real.exp_add]
    congr 1
    ring
  have hcontL : ∀ a b : ℝ, ContinuousOn L (Set.Icc a b) :=
    fun a b => fun t _ => (hdL t).continuousAt.continuousWithinAt
  have hcontL' : ∀ a b : ℝ, ContinuousOn L' (Set.Icc a b) :=
    fun a b => fun t _ => (hdL' t).continuousAt.continuousWithinAt
  constructor
  · obtain ⟨ξ, hξ, hξeq⟩ := exists_hasDerivAt_eq_slope L L' hββ (hcontL β' β)
      (fun x _ => hdL x)
    refine ⟨ξ, Set.Ioo_subset_Icc_self hξ, hmeanX, ?_⟩
    have hb : β - β' ≠ 0 := by linarith
    have h1 : L β - L β' = L' ξ * (β - β') := by
      rw [hξeq]
      field_simp
    have hL'ξ : L' ξ = -(L104.G K 1 ξ / partitionFn K ξ) := rfl
    have key : L β' - L β = (L104.G K 1 ξ / partitionFn K ξ) * (β - β') := by
      rw [hL'ξ] at h1
      linarith
    rw [hmean, ← key, Real.exp_sub, hexpL, hexpL]
  · set h := β - β' with hh
    have hpos : 0 < h := by rw [hh]; linarith
    set K₀ := (L β + L (2 * β' - β) - 2 * L β') / h ^ 2 with hK₀
    set φ : ℝ → ℝ := fun s => L (β' + s) + L (β' - s) - 2 * L β' - s ^ 2 * K₀ with hφ
    set φ' : ℝ → ℝ := fun s => L' (β' + s) - L' (β' - s) - 2 * s * K₀ with hφ'
    have hdφ : ∀ s, HasDerivAt φ (φ' s) s := by
      intro s
      have h1 := (hdL (β' + s)).comp_const_add β' s
      have h2 := (hdL (β' - s)).comp_const_sub β' s
      have h3 := ((h1.add h2).sub_const (2 * L β')).sub ((hasDerivAt_pow 2 s).mul_const K₀)
      refine h3.congr_deriv ?_
      rw [hφ']
      simp only
      push_cast
      ring
    have hφ0 : φ 0 = φ h := by
      rw [hφ]
      simp only
      rw [show β' + h = β by rw [hh]; ring, show β' - h = 2 * β' - β by rw [hh]; ring, hK₀]
      field_simp
      ring
    obtain ⟨s₁, hs₁, hs₁eq⟩ := exists_hasDerivAt_eq_zero hpos
      (fun t _ => (hdφ t).continuousAt.continuousWithinAt) hφ0 (fun s _ => hdφ s)
    have hs₁pos : 0 < s₁ := hs₁.1
    obtain ⟨ξ, hξ, hξeq⟩ := exists_hasDerivAt_eq_slope L' L'' (by linarith : β' - s₁ < β' + s₁)
      (hcontL' _ _) (fun x _ => hdL' x)
    have hK₀ξ : L'' ξ = K₀ := by
      rw [hξeq, show β' + s₁ - (β' - s₁) = 2 * s₁ by ring, div_eq_iff (by positivity)]
      rw [hφ'] at hs₁eq
      simp only at hs₁eq
      linarith
    refine ⟨ξ, ⟨by linarith [hξ.1, hs₁.2], by linarith [hξ.2, hs₁.2]⟩, ?_, ?_⟩
    · rw [L104.gibbsVar_eq hK β _ (by fun_prop) (hZne β), hmeanX]
      have e : (∫ x in K, Real.exp (-(β' - β) * ‖x‖ ^ 2) ^ 2 * Real.exp (-β * ‖x‖ ^ 2)) =
          partitionFn K (2 * β' - β) := by
        unfold partitionFn
        congr 1
        funext x
        rw [sq, ← Real.exp_add, ← Real.exp_add]
        congr 1
        ring
      rw [e]
      have := hZne β
      have := hZne β'
      field_simp
    · rw [hvar, hK₀ξ, hK₀]
      have hh2 : h ^ 2 = (β' - β) ^ 2 := by rw [hh]; ring
      have hh0 : h ^ 2 ≠ 0 := by positivity
      rw [show (L β + L (2 * β' - β) - 2 * L β') / h ^ 2 * (β' - β) ^ 2 =
          L (2 * β' - β) + L β - (L β' + L β') by rw [← hh2]; field_simp; ring]
      rw [Real.exp_sub, Real.exp_add, Real.exp_add, hexpL, hexpL, hexpL]
      congr 1
      have := hZne β'
      field_simp
