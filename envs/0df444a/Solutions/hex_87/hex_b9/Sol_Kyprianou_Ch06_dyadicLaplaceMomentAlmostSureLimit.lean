-- Prove2me | solution 1 for Kyprianou.Ch06.dyadicLaplaceMomentAlmostSureLimit
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-29T08:51:12.104364+00:00
-- url     : https://prove2.me/submissions/f0276e2b-0940-4ce1-bf11-9762a9ac4729

import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
open MeasureTheory Filter Set
open scoped NNReal ENNReal Topology BigOperators
set_option autoImplicit false
theorem solution {Ω : Type} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (Z : ℕ → Ω → ℝ) (a : ℕ → ℝ)
    (hm : ∀ n, AEMeasurable (Z n) P)
    (hb : ∀ n, ∀ᵐ w ∂P, 0 ≤ Z n w ∧ Z n w ≤ 1)
    (ha : ∀ n, 0 ≤ a n)
    (hlim : Tendsto a atTop (nhds 0))
    (h1 : ∀ n, (∫ w, Z n w ∂P) = Real.exp (-(a n)))
    (h2 : ∀ n, (∫ w, (Z n w)^2 ∂P) = Real.exp (-2 * a (n+1))) :
    ∀ᵐ w ∂P, Tendsto (fun n => Z n w) atTop (nhds 1) := by
  let m : ℕ → ℝ := fun n => Real.exp (-(a n))
  let b : ℕ → ℝ := fun n => Real.exp (-(2 * a n))
  let Y : ℕ → Ω → ℝ := fun n w => (Z n w - m n)^2
  have hm1 : ∀ n, m n ≤ 1 := fun n =>
    Real.exp_le_one_iff.mpr (neg_nonpos.mpr (ha n))
  have hm0 : ∀ n, 0 ≤ m n := fun n => Real.exp_nonneg _
  have hi (n : ℕ) : Integrable (Z n) P := by
    apply Integrable.of_bound (hm n).aestronglyMeasurable 1
    filter_upwards [hb n] with w hw
    simpa [Real.norm_eq_abs,abs_of_nonneg hw.1] using hw.2
  have hi2 (n : ℕ) : Integrable (fun w => (Z n w)^2) P := by
    apply Integrable.of_bound ((hm n).pow_const 2).aestronglyMeasurable 1
    filter_upwards [hb n] with w hw
    rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
    nlinarith [mul_nonneg hw.1 (sub_nonneg.mpr hw.2)]
  have hY (n : ℕ) : Integrable (Y n) P := by
    apply Integrable.of_bound (((hm n).sub aemeasurable_const).pow_const 2).aestronglyMeasurable 1
    filter_upwards [hb n] with w hw
    change |(Z n w - m n)^2| ≤ 1
    rw [abs_of_nonneg (sq_nonneg _)]
    nlinarith [mul_nonneg (show 0 ≤ 1-(Z n w-m n) by linarith [hm0 n,hw.2])
      (show 0 ≤ 1+(Z n w-m n) by linarith [hm1 n,hw.1])]
  have hv (n : ℕ) : (∫ w, Y n w ∂P) = b (n+1) - b n := by
    have he : Y n = fun w => (Z n w)^2 - (2*m n)*Z n w + (m n)^2 := by
      funext w
      dsimp [Y]
      ring
    rw [he]
    have hA := integral_add ((hi2 n).sub ((hi n).const_mul (2*m n)))
      (integrable_const ((m n)^2) (μ := P))
    change (∫ w, (Z n w)^2 - (2*m n)*Z n w + (m n)^2 ∂P) = _ at hA
    rw [hA]
    have hB := integral_sub (hi2 n) ((hi n).const_mul (2*m n))
    change (∫ w, (Z n w)^2 - (2*m n)*Z n w ∂P) = _ at hB
    change (∫ w, (Z n w)^2 - (2*m n)*Z n w ∂P) + (∫ w : Ω, (m n)^2 ∂P) = _
    rw [hB,integral_const_mul,h1,h2,integral_const]
    simp [measureReal_def,measure_univ]
    have hsq : (m n)^2 = b n := by
      dsimp [m,b]
      rw [pow_two,← Real.exp_add]
      congr 1
      ring
    change b (n+1) - 2*m n*m n + (m n)^2 = b (n+1) - b n
    rw [← hsq]
    ring
  have hd (n : ℕ) : 0 ≤ b (n+1) - b n := by
    rw [← hv]
    exact integral_nonneg (fun w => sq_nonneg _)
  let V : ℕ → Ω → ℝ≥0∞ := fun n w => ENNReal.ofReal (Y n w)
  have hVm (n : ℕ) : AEMeasurable (V n) P :=
    ((hm n).sub aemeasurable_const).pow_const 2 |>.ennreal_ofReal
  have hVI (n : ℕ) : (∫⁻ w, V n w ∂P) = ENNReal.ofReal (b (n+1)-b n) := by
    rw [← hv]
    exact (ofReal_integral_eq_lintegral_ofReal (hY n)
      (Eventually.of_forall (fun w => sq_nonneg _))).symm
  have hsum : (∑' n, ∫⁻ w, V n w ∂P) ≤ 1 := by
    rw [ENNReal.tsum_eq_iSup_nat]
    apply iSup_le
    intro N
    rw [Finset.sum_congr rfl (fun n _ => hVI n)]
    have hF : (∑ n ∈ Finset.range N, ENNReal.ofReal (b (n+1)-b n)) =
        ENNReal.ofReal (b N-b 0) := by
      induction N with
      | zero => simp
      | succ N ih =>
        rw [Finset.sum_range_succ,ih,← ENNReal.ofReal_add]
        · congr 1
          ring
        · have hbmono : Monotone b := monotone_nat_of_le_succ (fun n => sub_nonneg.mp (hd n))
          exact sub_nonneg.mpr (hbmono (Nat.zero_le N))
        · exact hd N
    rw [hF,← ENNReal.ofReal_one]
    apply ENNReal.ofReal_le_ofReal
    have hbn : b N ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [ha N])
    have hb0 : 0 ≤ b 0 := Real.exp_nonneg _
    linarith
  let W : Ω → ℝ≥0∞ := fun w => ∑' n, V n w
  have hWm : AEMeasurable W P := AEMeasurable.tsum hVm
  have hWI : (∫⁻ w, W w ∂P) ≠ ⊤ := by
    change (∫⁻ w, ∑' n, V n w ∂P) ≠ ⊤
    rw [lintegral_tsum hVm]
    exact ne_top_of_le_ne_top ENNReal.one_ne_top hsum
  have hfinite : ∀ᵐ w ∂P, W w < ⊤ := by
    have he := hWm.ae_eq_mk
    have hI : (∫⁻ w, hWm.mk W w ∂P) ≠ ⊤ := by
      rw [← lintegral_congr_ae he]
      exact hWI
    filter_upwards [ae_lt_top hWm.measurable_mk hI,he] with w hw he
    rwa [he]
  filter_upwards [hfinite] with w hw
  have hVsum : (∑' n, V n w) ≠ ⊤ := hw.ne
  have hVs : Summable (fun n => (V n w).toReal) := ENNReal.summable_toReal hVsum
  have ht := hVs.tendsto_atTop_zero
  have hYs : Tendsto (fun n => Y n w) atTop (nhds 0) := by
    simpa [V, Y, ENNReal.toReal_ofReal, sq_nonneg] using ht
  have hmLim : Tendsto m atTop (nhds 1) := by
    simpa [m,Function.comp_def] using (Real.continuous_exp.continuousAt.tendsto.comp hlim.neg)
  have hAbs : Tendsto (fun n => |Z n w - m n|) atTop (nhds 0) := by
    simpa [Y,Real.sqrt_sq_eq_abs] using hYs.sqrt
  have hDiff : Tendsto (fun n => Z n w-m n) atTop (nhds 0) := by
    rw [Metric.tendsto_atTop] at hAbs ⊢
    intro e he
    obtain ⟨N,hN⟩ := hAbs e he
    exact ⟨N,fun n hn => by simpa [Real.dist_eq,abs_abs] using hN n hn⟩
  simpa using hDiff.add hmLim
