-- Prove2me | solution 1 for Kyprianou.Ch07.clippedNonDiracProbabilityHasPositiveVarianceV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-03T19:55:58.761213+00:00
-- url     : https://prove2.me/submissions/e50a543d-a03e-4fe0-9777-f41c6fceeda4

import Mathlib.MeasureTheory.Measure.Support
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Topology.Order.Compact
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Complex.Basic
open MeasureTheory Set Filter
open scoped ENNReal Topology
set_option autoImplicit false
set_option maxHeartbeats 850000


theorem solution
    (M : Measure ℝ) [IsProbabilityMeasure M] (hM : ∀ x : ℝ, M ≠ Measure.dirac x) :
    ∃ R : ℝ, 0 < R ∧
      let S := Ioo (-R) R
      let N := (M S)⁻¹ • M.restrict S
      0 < M S ∧ IsProbabilityMeasure N ∧
        (∀ᵐ x ∂N, |x| ≤ R) ∧
        0 < ∫ x, (x - ∫ y, y ∂N)^2 ∂N := by

  have hM0 : M ≠ 0 := by
    intro he; have hn := measure_univ (μ := M); simpa [he] using hn
  obtain ⟨x,hx⟩ := Measure.nonempty_support hM0
  have hex : ∃ y ∈ M.support, y ≠ x := by
    by_contra! h
    have hae : (fun z : ℝ => z) =ᵐ[M] fun _ => x := by
      filter_upwards [Measure.support_mem_ae (μ := M)] with z hz using h z hz
    have he : M.map (fun z : ℝ => z) = M.map (fun _ : ℝ => x) := Measure.map_congr hae
    simp only [Measure.map_id', Measure.map_const,measure_univ,one_smul] at he
    exact hM x he
  obtain ⟨y,hy,hxy⟩ := hex
  let R := max |x| |y| + 1
  have hR : 0 < R := by dsimp [R]; exact add_pos_of_nonneg_of_pos ((abs_nonneg x).trans (le_max_left _ _)) zero_lt_one
  let S := Ioo (-R) R
  have hxS : x ∈ S := abs_lt.mp ((le_max_left _ _).trans_lt (lt_add_one _))
  have hyS : y ∈ S := abs_lt.mp ((le_max_right _ _).trans_lt (lt_add_one _))
  have hs : 0 < M S := (Measure.mem_support_iff_forall x).mp hx S (isOpen_Ioo.mem_nhds hxS)
  let N := (M S)⁻¹ • M.restrict S
  have hN : IsProbabilityMeasure N := by
    constructor
    simp only [N,Measure.smul_apply,Measure.restrict_apply_univ,smul_eq_mul]
    exact ENNReal.inv_mul_cancel hs.ne' (measure_ne_top _ _)
  letI : IsProbabilityMeasure N := hN
  have hxs : x ∈ (M.restrict S).support :=
    Measure.interior_inter_support ⟨by rwa [isOpen_Ioo.interior_eq],hx⟩
  have hys : y ∈ (M.restrict S).support :=
    Measure.interior_inter_support ⟨by rwa [isOpen_Ioo.interior_eq],hy⟩
  have mulPos : 0 < (M S)⁻¹ := by simp [ENNReal.inv_pos,measure_ne_top _ _]
  have hshow (z : ℝ) (hz : z ∈ (M.restrict S).support) : z ∈ N.support := by
    rw [Measure.mem_support_iff_forall] at hz ⊢
    intro U hU
    rw [show N U = (M S)⁻¹ * (M.restrict S) U from Measure.smul_apply _ _ _]
    exact ENNReal.mul_pos mulPos.ne' (hz U hU).ne'
  refine ⟨R,hR,hs,hN,?_,?_⟩
  · have hset : ∀ᵐ z ∂N, z ∈ S := by
      change N Sᶜ = 0
      dsimp only [N]
      rw [Measure.smul_apply,Measure.restrict_apply (show MeasurableSet Sᶜ from measurableSet_Ioo.compl),Set.compl_inter_self,measure_empty,smul_zero]
    exact hset.mono fun z hz => (abs_lt.mpr hz).le
  · let m := ∫ z, z ∂N
    obtain ⟨z,hz,hzm⟩ : ∃ z ∈ N.support, z ≠ m := by
      by_cases h : x = m
      · exact ⟨y,hshow y hys, by simpa only [← h] using hxy⟩
      · exact ⟨x,hshow x hxs,h⟩
    let b := |z-m|/2
    have hb : 0 < b := by dsimp [b]; positivity
    let U := {w : ℝ | b < |w-m|}
    have hU : IsOpen U := isOpen_lt continuous_const (continuous_abs.comp (continuous_id.sub continuous_const))
    have hzU : z ∈ U := by dsimp [U,b]; linarith [abs_pos.mpr (sub_ne_zero.mpr hzm)]
    have hNpos : 0 < N U := (Measure.mem_support_iff_forall z).mp hz U (hU.mem_nhds hzU)
    have hbnd : ∀ᵐ w ∂N, |w| ≤ R := by
      have hset : ∀ᵐ z ∂N, z ∈ S := by
        change N Sᶜ = 0
        dsimp only [N]
        rw [Measure.smul_apply,Measure.restrict_apply (show MeasurableSet Sᶜ from measurableSet_Ioo.compl),Set.compl_inter_self,measure_empty,smul_zero]
      exact hset.mono fun w hw => (abs_lt.mpr hw).le
    have hi : Integrable (fun w : ℝ => (w-m)^2) N := by
      apply (integrable_const (μ := N) ((R+|m|)^2)).mono' (by fun_prop)
      filter_upwards [hbnd] with w hw
      rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
      have ha : |w-m| ≤ R+|m| := (abs_sub _ _).trans (add_le_add hw le_rfl)
      simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) ha 2
    change 0 < ∫ w, (w-m)^2 ∂N
    calc
      0 < ∫ w in U, b^2 ∂N := by
        rw [setIntegral_const,smul_eq_mul,Measure.real]
        exact mul_pos (ENNReal.toReal_pos hNpos.ne' (measure_ne_top _ _)) (sq_pos_of_pos hb)
      _ ≤ ∫ w in U, (w-m)^2 ∂N := by
        apply setIntegral_mono_on (integrable_const _).integrableOn hi.integrableOn hU.measurableSet
        intro w hw
        have hw' : b ≤ |w-m| := (show b < |w-m| from hw).le
        simpa only [sq_abs] using pow_le_pow_left₀ hb.le hw' 2
      _ ≤ _ := setIntegral_le_integral hi (Eventually.of_forall fun _ => sq_nonneg _)
