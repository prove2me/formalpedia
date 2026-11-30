-- Prove2me | solution 1 for EthierKurtz.boundaryDiffusionGraph_reflect
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T13:36:55.400712+00:00
-- url     : https://prove2.me/submissions/ec7297e0-51e2-40d0-bf94-524392628f2f

import Definitions.hex_fe.hex_73.Def_EthierKurtz_diffusionBoundaryTests
import Definitions.hex_85.hex_86.Def_EthierKurtz_boundaryDiffusionGraph

open Filter MeasureTheory
open scoped Topology ENNReal

namespace EKReflectAux

open EthierKurtz

lemma B_reflect (a b : ℝ → ℝ) (r x : ℝ) :
    boundaryDriftPrimitive (fun y => a (-y)) (fun y => -b (-y)) (-r) x =
      boundaryDriftPrimitive a b r (-x) := by
  unfold boundaryDriftPrimitive
  have : (fun y => 2 * -b (-y) / a (-y)) = fun y => -((fun z => 2 * b z / a z) (-y)) := by
    funext y; ring
  rw [this, intervalIntegral.integral_neg, intervalIntegral.integral_comp_neg (fun z => 2 * b z / a z), neg_neg,
    intervalIntegral.integral_symm, neg_neg]

lemma int_reflect (k : ℝ → ℝ) (r x : ℝ) :
    ∫ y in -r..x, k (-y) = -∫ y in r..(-x), k y := by
  rw [intervalIntegral.integral_comp_neg, neg_neg, intervalIntegral.integral_symm]

lemma min_neg_neg (u v : EReal) : min (-u) (-v) = -(max u v) := by
  rcases le_total u v with h | h
  · rw [max_eq_right h, min_eq_right (EReal.neg_le_neg_iff.2 h)]
  · rw [max_eq_left h, min_eq_left (EReal.neg_le_neg_iff.2 h)]

lemma max_neg_neg (u v : EReal) : max (-u) (-v) = -(min u v) := by
  rcases le_total u v with h | h
  · rw [min_eq_left h, max_eq_left (EReal.neg_le_neg_iff.2 h)]
  · rw [min_eq_right h, max_eq_right (EReal.neg_le_neg_iff.2 h)]

lemma set_reflect (e : EReal) (r : ℝ) :
    {x : ℝ | min (-e) ((-r : ℝ) : EReal) < (x : EReal) ∧ (x : EReal) < max (-e) ((-r : ℝ) : EReal)} =
      Neg.neg ⁻¹' {x : ℝ | min e (r : EReal) < (x : EReal) ∧ (x : EReal) < max e (r : EReal)} := by
  ext x
  simp only [Set.mem_ofPred_eq, Set.mem_preimage, EReal.coe_neg]
  rw [min_neg_neg, max_neg_neg]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨?_, ?_⟩
    · have := EReal.neg_lt_neg_iff.2 h2; rwa [neg_neg] at this
    · have := EReal.neg_lt_neg_iff.2 h1; rwa [neg_neg] at this
  · rintro ⟨h1, h2⟩
    refine ⟨?_, ?_⟩
    · have := EReal.neg_lt_neg_iff.2 h2; rwa [neg_neg] at this
    · have := EReal.neg_lt_neg_iff.2 h1; rwa [neg_neg] at this

lemma lintegral_reflect (S : Set ℝ) (U : ℝ → ℝ≥0∞) :
    ∫⁻ x in Neg.neg ⁻¹' S, U (-x) = ∫⁻ x in S, U x :=
  (Measure.measurePreserving_neg (volume : Measure ℝ)).setLIntegral_comp_preimage_emb
    (MeasurableEquiv.neg ℝ).measurableEmbedding U S

lemma tests_reflect (a b : ℝ → ℝ) (r : ℝ) (e : EReal) :
    diffusionBoundaryTests (fun y => a (-y)) (fun y => -b (-y)) (-r) (-e) =
      diffusionBoundaryTests a b r e := by
  have hB : boundaryDriftPrimitive (fun y => a (-y)) (fun y => -b (-y)) (-r) =
      fun x => boundaryDriftPrimitive a b r (-x) := funext (B_reflect a b r)
  unfold diffusionBoundaryTests
  simp only [hB]
  rw [set_reflect]
  have hm : ∀ x : ℝ, (∫ y in -r..x, 2 * Real.exp (boundaryDriftPrimitive a b r (-y)) / a (-y)) =
      -∫ y in r..(-x), 2 * Real.exp (boundaryDriftPrimitive a b r y) / a y :=
    fun x => int_reflect (fun z => 2 * Real.exp (boundaryDriftPrimitive a b r z) / a z) r x
  have hp : ∀ x : ℝ, (∫ y in -r..x, Real.exp (-boundaryDriftPrimitive a b r (-y))) =
      -∫ y in r..(-x), Real.exp (-boundaryDriftPrimitive a b r y) :=
    fun x => int_reflect (fun z => Real.exp (-boundaryDriftPrimitive a b r z)) r x
  simp only [hm, hp, abs_neg]
  refine Prod.ext ?_ ?_
  · exact lintegral_reflect _
      (fun x => ENNReal.ofReal (|∫ y in r..x, 2 * Real.exp (boundaryDriftPrimitive a b r y) / a y| *
        Real.exp (-boundaryDriftPrimitive a b r x)))
  · exact lintegral_reflect _
      (fun x => ENNReal.ofReal (|∫ y in r..x, Real.exp (-boundaryDriftPrimitive a b r y)| *
        (2 * Real.exp (boundaryDriftPrimitive a b r x) / a x)))

lemma tendsto_neg_FF (r₀ r₁ e : EReal) :
    Tendsto (fun x : ℝ => -x)
      (Filter.comap (fun x : ℝ => (x : EReal)) (𝓝[Set.Ioo (-r₁) (-r₀)] (-e)))
      (Filter.comap (fun x : ℝ => (x : EReal)) (𝓝[Set.Ioo r₀ r₁] e)) := by
  rw [tendsto_comap_iff]
  have h1 : Tendsto (fun z : EReal => -z) (𝓝[Set.Ioo (-r₁) (-r₀)] (-e)) (𝓝[Set.Ioo r₀ r₁] e) := by
    apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
    · have := (continuous_neg (G := EReal)).tendsto (-e)
      rw [neg_neg] at this
      exact this.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with z hz
      refine ⟨?_, ?_⟩
      · have := EReal.neg_lt_neg_iff.2 hz.2; rwa [neg_neg] at this
      · have := EReal.neg_lt_neg_iff.2 hz.1; rwa [neg_neg] at this
  have h2 := h1.comp (tendsto_comap (f := fun x : ℝ => (x : EReal)))
  refine h2.congr (fun x => ?_)
  simp [EReal.coe_neg]

end EKReflectAux

open EthierKurtz EKReflectAux in
theorem solution (r₀ r₁ : EReal) (a b : ℝ → ℝ) (r : ℝ)
    (q : Fin 2 → ℝ) :
    (∀ x : ℝ, boundaryDriftPrimitive (fun y => a (-y)) (fun y => -b (-y)) (-r) x =
      boundaryDriftPrimitive a b r (-x)) ∧
    (∀ e : EReal, diffusionBoundaryTests (fun y => a (-y)) (fun y => -b (-y)) (-r) (-e) =
      diffusionBoundaryTests a b r e) ∧
    (∀ (f g : C(Set.Icc r₀ r₁, ℝ)) (f' g' : C(Set.Icc (-r₁) (-r₀), ℝ)),
      (∀ x : ℝ, intervalRealRestriction f' x = intervalRealRestriction f (-x)) →
      (∀ x : ℝ, intervalRealRestriction g' x = intervalRealRestriction g (-x)) →
      (f, g) ∈ boundaryDiffusionGraph r₀ r₁ a b r q →
      (f', g') ∈ boundaryDiffusionGraph (-r₁) (-r₀) (fun y => a (-y)) (fun y => -b (-y)) (-r)
        (fun i => q (Fin.rev i))) := by
  refine ⟨B_reflect a b r, tests_reflect a b r, ?_⟩
  intro f g f' g' hf' hg' hmem
  obtain ⟨hc, he, hbd⟩ := hmem
  have hF : intervalRealRestriction f' = fun x => intervalRealRestriction f (-x) := funext hf'
  have hG : intervalRealRestriction g' = fun x => intervalRealRestriction g (-x) := funext hg'
  have hd1 : deriv (intervalRealRestriction f') =
      fun x => -deriv (intervalRealRestriction f) (-x) := by
    rw [hF]; funext x; exact deriv_comp_neg _ x
  have hd2 : deriv (deriv (intervalRealRestriction f')) =
      fun x => deriv (deriv (intervalRealRestriction f)) (-x) := by
    rw [hd1]; funext x
    rw [deriv.fun_neg, deriv_comp_neg, neg_neg]
  have hmaps : Set.MapsTo (fun x : ℝ => -x) {x : ℝ | -r₁ < (x : EReal) ∧ (x : EReal) < -r₀}
      {x : ℝ | r₀ < (x : EReal) ∧ (x : EReal) < r₁} := by
    intro x hx
    refine ⟨?_, ?_⟩
    · have := EReal.neg_lt_neg_iff.2 hx.2; rwa [neg_neg, ← EReal.coe_neg] at this
    · have := EReal.neg_lt_neg_iff.2 hx.1; rwa [neg_neg, ← EReal.coe_neg] at this
  have hBfun : boundaryDriftPrimitive (fun y => a (-y)) (fun y => -b (-y)) (-r) =
      fun x => boundaryDriftPrimitive a b r (-x) := funext (B_reflect a b r)
  refine ⟨?_, ?_, ?_⟩
  · show ContDiffOn ℝ 2 (intervalRealRestriction f') _
    rw [hF]
    exact hc.comp (contDiff_neg.contDiffOn) hmaps
  · intro x hx
    show intervalRealRestriction g' x = _
    rw [hd2, hd1, hg']
    simp only
    rw [he (-x) (hmaps hx)]
    ring
  · intro i
    -- direct case analysis
    have hgen : ∀ (j : Fin 2), Fin.rev i = j →
        (if i = 0 then -r₁ else -r₀) = -(if j = 0 then r₀ else r₁) →
        ((if j = 0 then (1 : ℝ) else -1) = -(if i = 0 then (1 : ℝ) else -1)) →
        ((diffusionBoundaryTests (fun y => a (-y)) (fun y => -b (-y)) (-r)
            (if i = 0 then -r₁ else -r₀)).1 < ∞ →
          (diffusionBoundaryTests (fun y => a (-y)) (fun y => -b (-y)) (-r)
            (if i = 0 then -r₁ else -r₀)).2 = ∞ →
          Tendsto (intervalRealRestriction g')
            (Filter.comap (fun x : ℝ => (x : EReal)) (𝓝[Set.Ioo (-r₁) (-r₀)]
              (if i = 0 then -r₁ else -r₀))) (𝓝 0)) ∧
        ((diffusionBoundaryTests (fun y => a (-y)) (fun y => -b (-y)) (-r)
            (if i = 0 then -r₁ else -r₀)).1 < ∞ →
          (diffusionBoundaryTests (fun y => a (-y)) (fun y => -b (-y)) (-r)
            (if i = 0 then -r₁ else -r₀)).2 < ∞ → ∃ L H : ℝ,
          Tendsto (intervalRealRestriction g')
            (Filter.comap (fun x : ℝ => (x : EReal)) (𝓝[Set.Ioo (-r₁) (-r₀)]
              (if i = 0 then -r₁ else -r₀))) (𝓝 H) ∧
          Tendsto (fun x => Real.exp (boundaryDriftPrimitive (fun y => a (-y))
              (fun y => -b (-y)) (-r) x) * deriv (intervalRealRestriction f') x)
            (Filter.comap (fun x : ℝ => (x : EReal)) (𝓝[Set.Ioo (-r₁) (-r₀)]
              (if i = 0 then -r₁ else -r₀))) (𝓝 L) ∧
          q (Fin.rev i) * H = (if i = 0 then 1 else -1) * (1 - q (Fin.rev i)) * L) := by
      intro j hj hej hs
      rw [hej, tests_reflect, hj]
      obtain ⟨hx, hr⟩ := hbd j
      have hT := tendsto_neg_FF r₀ r₁ (if j = 0 then r₀ else r₁)
      refine ⟨fun hu hv => ?_, fun hu hv => ?_⟩
      · rw [hG]; exact (hx hu hv).comp hT
      · obtain ⟨L, H, t1, t2, t3⟩ := hr hu hv
        refine ⟨-L, H, by rw [hG]; exact t1.comp hT, ?_, ?_⟩
        · rw [hBfun, hd1]
          have := (t2.comp hT).neg
          refine this.congr (fun x => ?_)
          simp only [Function.comp]
          ring
        · rw [t3, hs]; ring
    fin_cases i
    · exact hgen 1 rfl (by simp) (by simp)
    · exact hgen 0 rfl (by simp) (by simp)
