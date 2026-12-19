-- Prove2me | solution 1 for UniformKIV.gaussian_sq_norm_eq
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T00:17:53.716741+00:00
-- url     : https://prove2.me/submissions/bcb96498-ccd5-49b7-b02e-261379d6f877

import Mathlib
import Definitions.hex_8e.hex_a1.Def_UniformKIV_Spectral
import Definitions.hex_39.hex_8e.Def_UniformKIV_Gaussian

open scoped InnerProductSpace
open MeasureTheory ProbabilityTheory UniformKIV

namespace UniformKIV.GSQ

lemma integral_sq_gaussianReal (v : NNReal) : ∫ x, x ^ 2 ∂gaussianReal 0 v = v := by
  have h := variance_id_gaussianReal (μ := (0 : ℝ)) (v := v)
  rw [variance_of_integral_eq_zero aemeasurable_id integral_id_gaussianReal] at h
  simpa using h

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

lemma outer_apply' (x y v : E) : outer x y v = ⟪y, v⟫_ℝ • x := by
  simp [outer]

lemma norm_outer_le (x y : E) : ‖outer x y‖ ≤ ‖x‖ * ‖y‖ := by
  unfold outer
  rw [ContinuousLinearMap.norm_smulRight_apply]; simp [mul_comm]

lemma continuous_outer : Continuous (fun p : E × E => outer p.1 p.2) := by
  unfold outer; fun_prop

lemma hasSum_sq {ι : Type*} (b : HilbertBasis ι ℝ E) (v : E) :
    HasSum (fun i => ⟪b i, v⟫_ℝ ^ 2) (‖v‖ ^ 2) := by
  have := b.hasSum_inner_mul_inner v v
  rw [real_inner_self_eq_norm_sq] at this
  have e : (fun i => ⟪b i, v⟫_ℝ ^ 2) = fun i => ⟪v, b i⟫_ℝ * ⟪b i, v⟫_ℝ := by
    funext i; rw [real_inner_comm (b i) v, sq]
  rw [e]; exact this

/-- `∫⁻ ‖g‖² = Σ_i ∫⁻ ⟪b_i, g⟫²` for a countable Hilbert basis. -/
lemma lintegral_sq_norm {Ω ι : Type*} [MeasurableSpace Ω] [Countable ι] (b : HilbertBasis ι ℝ E)
    (Q : Measure Ω) (g : Ω → E) (hg : AEStronglyMeasurable g Q) :
    ∫⁻ ω, ENNReal.ofReal (‖g ω‖ ^ 2) ∂Q =
      ∑' i, ∫⁻ ω, ENNReal.ofReal (⟪b i, g ω⟫_ℝ ^ 2) ∂Q := by
  rw [← lintegral_tsum]
  · congr 1; funext ω
    have h := hasSum_sq b (g ω)
    rw [← h.tsum_eq, ENNReal.ofReal_tsum_of_nonneg (fun i => sq_nonneg _) h.summable]
  · intro i
    have : AEStronglyMeasurable (fun ω => ⟪b i, g ω⟫_ℝ) Q :=
      ((innerSL ℝ (b i)).continuous.comp_aestronglyMeasurable hg)
    exact (this.pow 2).aemeasurable.ennreal_ofReal

end UniformKIV.GSQ

open UniformKIV.GSQ in
theorem solution {Ω E : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [TopologicalSpace.SeparableSpace E] [MeasurableSpace E] [BorelSpace E]
    (P : Measure Ω) [IsProbabilityMeasure P] (f : Ω → E) (hf : AEStronglyMeasurable f P)
    (hf2 : Integrable (fun ω => ‖f ω‖ ^ 2) P)
    (ν : Measure E) (hν : IsGaussianWithCov ν (∫ ω, outer (f ω) (f ω) ∂P)) :
    ∫ z, ‖z‖ ^ 2 ∂ν = ∫ ω, ‖f ω‖ ^ 2 ∂P := by
  obtain ⟨w, b, hb⟩ := exists_hilbertBasis ℝ E
  haveI : Countable w := by
    have hdisj : Pairwise (fun i j : w => Disjoint (Metric.ball (b i) (1 / 2)) (Metric.ball (b j) (1 / 2))) := by
      intro i j hij
      refine Metric.ball_disjoint_ball ?_
      rw [dist_eq_norm]
      have h1 : ‖b i - b j‖ ^ 2 = 2 := by
        rw [@norm_sub_sq_real, b.orthonormal.1 i, b.orthonormal.1 j,
          b.orthonormal.2 hij]; norm_num
      nlinarith [norm_nonneg (b i - b j)]
    have := Pairwise.countable_of_isOpen_disjoint hdisj (fun _ => Metric.isOpen_ball)
      (fun i => ⟨b i, Metric.mem_ball_self (by norm_num)⟩)
    exact this
  haveI : IsProbabilityMeasure ν := hν.1
  set C := ∫ ω, outer (f ω) (f ω) ∂P with hCdef
  have hint : Integrable (fun ω => outer (f ω) (f ω)) P := by
    have hm : AEStronglyMeasurable (fun ω => outer (f ω) (f ω)) P :=
      continuous_outer.comp_aestronglyMeasurable (hf.prodMk hf)
    refine hf2.mono' hm (Filter.Eventually.of_forall fun ω => ?_)
    exact (norm_outer_le _ _).trans (by rw [sq])
  -- ⟪h, C h⟫ = ∫ ⟪f, h⟫²
  have hCh : ∀ h : E, ⟪h, C h⟫_ℝ = ∫ ω, ⟪h, f ω⟫_ℝ ^ 2 ∂P := by
    intro h
    rw [hCdef, ContinuousLinearMap.integral_apply hint]
    have hi : Integrable (fun ω => outer (f ω) (f ω) h) P :=
      (ContinuousLinearMap.apply ℝ E h).integrable_comp hint
    rw [← integral_inner hi]
    congr 1; funext ω
    rw [outer_apply', inner_smul_right, real_inner_comm h (f ω), sq]
  -- ∫ ⟪z, h⟫² dν = ⟪h, C h⟫
  have hZ : ∀ h : E, ∫ z, ⟪z, h⟫_ℝ ^ 2 ∂ν = ∫ ω, ⟪h, f ω⟫_ℝ ^ 2 ∂P := by
    intro h
    have hm : Measurable (fun z : E => ⟪z, h⟫_ℝ) :=
      (continuous_id.inner continuous_const).measurable
    have e : ∫ z, ⟪z, h⟫_ℝ ^ 2 ∂ν = ∫ x, x ^ 2 ∂(ν.map fun z => ⟪z, h⟫_ℝ) := by
      rw [integral_map hm.aemeasurable (by fun_prop)]
    rw [e, hν.2 h, integral_sq_gaussianReal, hCh h, Real.coe_toNNReal _
      (integral_nonneg fun ω => sq_nonneg _)]
  -- lintegral identities
  have hL1 := lintegral_sq_norm b ν id aestronglyMeasurable_id
  have hL2 := lintegral_sq_norm b P f hf
  have hterm : ∀ i : w, ∫⁻ z, ENNReal.ofReal (⟪b i, id z⟫_ℝ ^ 2) ∂ν =
      ∫⁻ ω, ENNReal.ofReal (⟪b i, f ω⟫_ℝ ^ 2) ∂P := by
    intro i
    have hiZ : Integrable (fun z : E => ⟪z, b i⟫_ℝ ^ 2) ν := by
      have hm : Measurable (fun z : E => ⟪z, b i⟫_ℝ) :=
        (continuous_id.inner continuous_const).measurable
      have hmap : Integrable (fun x : ℝ => x ^ 2) (ν.map fun z => ⟪z, b i⟫_ℝ) := by
        rw [hν.2 (b i)]
        exact (memLp_id_gaussianReal' 2 (by norm_num)).integrable_sq
      exact (integrable_map_measure (by fun_prop) hm.aemeasurable).1 hmap
    have hiF : Integrable (fun ω => ⟪b i, f ω⟫_ℝ ^ 2) P := by
      refine hf2.mono' (((innerSL ℝ (b i)).continuous.comp_aestronglyMeasurable hf).pow 2)
        (Filter.Eventually.of_forall fun ω => ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      have := abs_real_inner_le_norm (b i) (f ω)
      rw [b.orthonormal.1 i, one_mul] at this
      have h0 : |⟪b i, f ω⟫_ℝ| ^ 2 ≤ ‖f ω‖ ^ 2 :=
        pow_le_pow_left₀ (abs_nonneg _) this 2
      simpa [sq_abs] using h0
    rw [← ofReal_integral_eq_lintegral_ofReal _ (Filter.Eventually.of_forall fun _ => sq_nonneg _),
      ← ofReal_integral_eq_lintegral_ofReal hiF (Filter.Eventually.of_forall fun _ => sq_nonneg _)]
    · congr 1
      have := hZ (b i)
      simp only [id]
      rw [← this]; congr 1; funext z; rw [real_inner_comm]
    · simpa [id, real_inner_comm] using hiZ
  have hL : ∫⁻ z, ENNReal.ofReal (‖id z‖ ^ 2) ∂ν = ∫⁻ ω, ENNReal.ofReal (‖f ω‖ ^ 2) ∂P := by
    rw [hL1, hL2]; exact tsum_congr hterm
  rw [integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall fun _ => sq_nonneg _)
      (by fun_prop),
    integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall fun _ => sq_nonneg _)
      (hf.norm.pow 2)]
  simp only [id] at hL
  rw [hL]
