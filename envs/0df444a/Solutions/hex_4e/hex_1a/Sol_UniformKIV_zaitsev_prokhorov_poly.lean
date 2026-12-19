-- Prove2me | solution 1 for UniformKIV.zaitsev_prokhorov_poly
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T08:37:47.573423+00:00
-- url     : https://prove2.me/submissions/0c217efc-f3e5-4c47-b677-05095acd7a1e
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Definitions.hex_8e.hex_a1.Def_UniformKIV_Spectral
import Definitions.hex_39.hex_8e.Def_UniformKIV_Gaussian
import Theorems.hex_7d.hex_d7.Thm_UniformKIV_zaitsev_lemma_7_2
import Theorems.hex_de.hex_79.Thm_UniformKIV_gaussian_norm_upper_tail

open scoped InnerProductSpace Pointwise
open MeasureTheory ProbabilityTheory UniformKIV

namespace UniformKIV.ZP7

section Outer
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

lemma outer_apply' (x y v : E) : outer x y v = ⟪y, v⟫_ℝ • x := by
  simp [outer]

lemma norm_outer_le (x y : E) : ‖outer x y‖ ≤ ‖x‖ * ‖y‖ := by
  unfold outer
  rw [ContinuousLinearMap.norm_smulRight_apply]; simp [mul_comm]

lemma continuous_outer : Continuous (fun p : E × E => outer p.1 p.2) := by
  unfold outer; fun_prop

lemma quad [CompleteSpace E] {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (f : Ω → E)
    (hf : AEStronglyMeasurable f P) (hf2 : Integrable (fun ω => ‖f ω‖ ^ 2) P) (h : E) :
    ⟪h, (∫ ω, outer (f ω) (f ω) ∂P) h⟫_ℝ = ∫ ω, ⟪h, f ω⟫_ℝ ^ 2 ∂P := by
  have hint : Integrable (fun ω => outer (f ω) (f ω)) P := by
    have hm : AEStronglyMeasurable (fun ω => outer (f ω) (f ω)) P :=
      continuous_outer.comp_aestronglyMeasurable (hf.prodMk hf)
    refine hf2.mono' hm (Filter.Eventually.of_forall fun ω => ?_)
    exact (norm_outer_le _ _).trans (by rw [sq])
  rw [ContinuousLinearMap.integral_apply hint]
  have hi : Integrable (fun ω => outer (f ω) (f ω) h) P :=
    (ContinuousLinearMap.apply ℝ E h).integrable_comp hint
  rw [← integral_inner hi]
  congr 1; funext ω
  rw [outer_apply', inner_smul_right, real_inner_comm h (f ω), sq]

end Outer

section Gauss
variable {H F : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [MeasurableSpace H] [BorelSpace H]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
  [MeasurableSpace F] [BorelSpace F]

lemma gauss_map {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (f : Ω → H)
    (hf : AEStronglyMeasurable f P) (hf2 : Integrable (fun ω => ‖f ω‖ ^ 2) P)
    (ν : Measure H) (hν : IsGaussianWithCov ν (∫ ω, outer (f ω) (f ω) ∂P)) (T : H →L[ℝ] F) :
    IsGaussianWithCov (ν.map T) (∫ ω, outer (T (f ω)) (T (f ω)) ∂P) := by
  haveI := hν.1
  refine ⟨Measure.isProbabilityMeasure_map T.measurable.aemeasurable, fun h => ?_⟩
  have hm : Measurable (fun z : F => ⟪z, h⟫_ℝ) := (continuous_id.inner continuous_const).measurable
  rw [Measure.map_map hm T.measurable]
  have e : (fun z : F => ⟪z, h⟫_ℝ) ∘ T = fun x => ⟪x, (ContinuousLinearMap.adjoint T) h⟫_ℝ := by
    funext x; simp [ContinuousLinearMap.adjoint_inner_right]
  have hTf : AEStronglyMeasurable (fun ω => T (f ω)) P := T.continuous.comp_aestronglyMeasurable hf
  have hTf2 : Integrable (fun ω => ‖T (f ω)‖ ^ 2) P := by
    refine (hf2.const_mul (‖T‖ ^ 2)).mono' (hTf.norm.pow 2) (Filter.Eventually.of_forall fun ω => ?_)
    rw [Real.norm_eq_abs, abs_pow, abs_norm, ← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (T.le_opNorm _) 2
  rw [e, hν.2, quad P f hf hf2, quad P _ hTf hTf2]
  congr 3; funext ω
  rw [real_inner_comm, ContinuousLinearMap.adjoint_inner_right, real_inner_comm]

lemma charFun_eq_map (ν : Measure F) (t : F) :
    charFun ν t = charFun (ν.map fun x => ⟪x, t⟫_ℝ) 1 := by
  have hm : Measurable (fun z : F => ⟪z, t⟫_ℝ) := (continuous_id.inner continuous_const).measurable
  rw [charFun_apply, charFun_apply_real, integral_map hm.aemeasurable (by fun_prop)]
  simp

lemma gauss_unique [SecondCountableTopology F] {μ ν : Measure F} {C : F →L[ℝ] F}
    (hμ : IsGaussianWithCov μ C) (hν : IsGaussianWithCov ν C) : μ = ν := by
  haveI := hμ.1; haveI := hν.1
  refine Measure.ext_of_charFun (funext fun t => ?_)
  rw [charFun_eq_map μ, charFun_eq_map ν, hμ.2, hν.2]

end Gauss

section Maps
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [TopologicalSpace.SeparableSpace H] [MeasurableSpace H] [BorelSpace H]
lemma bdd_int (ρ : Measure H) [IsProbabilityMeasure ρ] {a : ℝ} (ha : ∀ᵐ x ∂ρ, ‖x‖ ≤ a) :
    Integrable (fun x : H => x) ρ ∧ Integrable (fun x : H => ‖x‖ ^ 2) ρ := by
  refine ⟨(integrable_const a).mono' aestronglyMeasurable_id (ha.mono fun x hx => hx), ?_⟩
  refine (integrable_const (a ^ 2)).mono' (continuous_norm.pow 2).aestronglyMeasurable
    (ha.mono fun x hx => ?_)
  rw [Real.norm_eq_abs, abs_pow, abs_norm]
  exact pow_le_pow_left₀ (norm_nonneg _) hx 2

lemma map_bdd (ρ : Measure H) {F : Type*} [NormedAddCommGroup F] [MeasurableSpace F]
    [BorelSpace F] (T : H → F) (hT : Continuous T) {a c : ℝ} (ha : ∀ᵐ x ∂ρ, ‖x‖ ≤ a)
    (hc : ∀ x, ‖T x‖ ≤ c * ‖x‖) (hc0 : 0 ≤ c) : ∀ᵐ y ∂(ρ.map T), ‖y‖ ≤ c * a := by
  rw [ae_map_iff hT.measurable.aemeasurable (measurableSet_le measurable_norm measurable_const)]
  exact ha.mono fun x hx => (hc x).trans (mul_le_mul_of_nonneg_left hx hc0)

lemma map_mean (ρ : Measure H) {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [CompleteSpace F] [TopologicalSpace.SeparableSpace F] [MeasurableSpace F] [BorelSpace F] (T : H →L[ℝ] F)
    (hi : Integrable (fun x : H => x) ρ) (hmean : ∫ x, x ∂ρ = 0) : ∫ y, y ∂(ρ.map T) = 0 := by
  have e := integral_map (μ := ρ) T.measurable.aemeasurable (f := fun y : F => y)
    aestronglyMeasurable_id
  rw [e, T.integral_comp_comm hi, hmean, map_zero]

lemma map_cov (ρ : Measure H) {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [CompleteSpace F] [TopologicalSpace.SeparableSpace F] [MeasurableSpace F] [BorelSpace F] (T : H →L[ℝ] F) :
    ∫ y, outer y y ∂(ρ.map T) = ∫ x, outer (T x) (T x) ∂ρ := by
  have hc : Continuous (fun y : F => outer y y) :=
    continuous_outer.comp (continuous_id.prodMk continuous_id)
  exact integral_map T.measurable.aemeasurable hc.aestronglyMeasurable

lemma pi_map_eq (ρ : Measure H) [IsProbabilityMeasure ρ] {F : Type*} [MeasurableSpace F]
    (T : H → F) (hT : Measurable T) (n : ℕ) :
    (Measure.pi fun _ : Fin n => ρ).map (fun u i => T (u i)) =
      Measure.pi fun _ : Fin n => ρ.map T := by
  haveI : IsProbabilityMeasure (ρ.map T) := Measure.isProbabilityMeasure_map hT.aemeasurable
  exact Measure.pi_map_pi (fun _ => hT.aemeasurable)
end Maps

section Smooth
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  [SecondCountableTopology E]

lemma toReal_le_add {μ : Measure E} [IsFiniteMeasure μ] {a b : ENNReal} {s : Set E}
    (ha : a ≠ ⊤) (hb : b ≠ ⊤) (h : μ s ≤ a + b) : (μ s).toReal ≤ a.toReal + b.toReal := by
  rw [← ENNReal.toReal_add ha hb]
  exact ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨ha, hb⟩) h

lemma smooth_upper (μ γ : Measure E) [IsProbabilityMeasure μ] [IsProbabilityMeasure γ]
    (β r : ℝ) (X : Set E) (hX : MeasurableSet X) :
    (μ X).toReal ≤ (((μ.prod γ).map (fun p => p.1 + β • p.2)) (Metric.cthickening r X)).toReal +
      (γ {w | r < ‖β • w‖}).toReal := by
  have hm : Measurable (fun p : E × E => p.1 + β • p.2) := by fun_prop
  have hT : MeasurableSet {w : E | r < ‖β • w‖} :=
    measurableSet_lt measurable_const (by fun_prop)
  rw [Measure.map_apply hm Metric.isClosed_cthickening.measurableSet]
  refine toReal_le_add (measure_ne_top _ _) (measure_ne_top _ _) ?_
  calc μ X = (μ.prod γ) (X ×ˢ Set.univ) := by
        rw [Measure.prod_prod, measure_univ, mul_one]
    _ ≤ (μ.prod γ) ((fun p : E × E => p.1 + β • p.2) ⁻¹' Metric.cthickening r X ∪
          (Set.univ ×ˢ {w | r < ‖β • w‖})) := by
        refine measure_mono fun p hp => ?_
        by_cases h : r < ‖β • p.2‖
        · exact Or.inr ⟨trivial, h⟩
        · refine Or.inl (Metric.mem_cthickening_of_dist_le _ p.1 r X hp.1 ?_)
          rw [dist_eq_norm]; simpa using (not_lt.1 h)
    _ ≤ _ := measure_union_le _ _
    _ = _ := by rw [Measure.prod_prod, measure_univ, one_mul]

lemma smooth_lower (ν γ : Measure E) [IsProbabilityMeasure ν] [IsProbabilityMeasure γ]
    (β r : ℝ) (Y : Set E) (hY : MeasurableSet Y) :
    (((ν.prod γ).map (fun p => p.1 + β • p.2)) Y).toReal ≤ (ν (Metric.cthickening r Y)).toReal +
      (γ {w | r < ‖β • w‖}).toReal := by
  have hm : Measurable (fun p : E × E => p.1 + β • p.2) := by fun_prop
  refine toReal_le_add (measure_ne_top _ _) (measure_ne_top _ _) ?_
  rw [Measure.map_apply hm hY]
  calc (ν.prod γ) ((fun p : E × E => p.1 + β • p.2) ⁻¹' Y)
      ≤ (ν.prod γ) (Metric.cthickening r Y ×ˢ Set.univ ∪ (Set.univ ×ˢ {w | r < ‖β • w‖})) := by
        refine measure_mono fun p hp => ?_
        by_cases h : r < ‖β • p.2‖
        · exact Or.inr ⟨trivial, h⟩
        · refine Or.inl ⟨Metric.mem_cthickening_of_dist_le _ _ r _ hp ?_, trivial⟩
          rw [dist_eq_norm]; simpa using (not_lt.1 h)
    _ ≤ _ := measure_union_le _ _
    _ = _ := by
        rw [Measure.prod_prod, Measure.prod_prod, measure_univ, measure_univ, mul_one, one_mul]

lemma sup_nbhd_subset {k : ℕ} (X : Set (EuclideanSpace ℝ (Fin k))) {ε : ℝ} (hε : 0 ≤ ε) :
    {y : EuclideanSpace ℝ (Fin k) | ∃ u ∈ X, ∀ j, |y j - u j| ≤ ε} ⊆
      Metric.cthickening (Real.sqrt k * ε) X := by
  rintro y ⟨u, hu, hyu⟩
  refine Metric.mem_cthickening_of_dist_le _ u _ X hu ?_
  rw [EuclideanSpace.dist_eq]
  have : ∑ j, dist (y j) (u j) ^ 2 ≤ ∑ _j : Fin k, ε ^ 2 := by
    refine Finset.sum_le_sum fun j _ => ?_
    rw [Real.dist_eq]; exact pow_le_pow_left₀ (abs_nonneg _) (hyu j) 2
  calc Real.sqrt (∑ j, dist (y j) (u j) ^ 2) ≤ Real.sqrt (∑ _j : Fin k, ε ^ 2) :=
        Real.sqrt_le_sqrt this
    _ = Real.sqrt k * ε := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_sq hε]

end Smooth

section StdGauss
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

lemma std_map_inner (v : E) :
    (stdGaussian E).map (fun x => ⟪v, x⟫_ℝ) = gaussianReal 0 (‖v‖ ^ 2).toNNReal := by
  have h := IsGaussian.map_eq_gaussianReal (μ := stdGaussian E) (innerSL ℝ v)
  rw [integral_strongDual_stdGaussian, variance_dual_stdGaussian, innerSL_apply_norm] at h
  simpa [innerSL_apply_apply] using h

lemma std_gauss_cov (β : ℝ) :
    IsGaussianWithCov ((stdGaussian E).map (fun x => β • x))
      ((β ^ 2) • ContinuousLinearMap.id ℝ E) := by
  have hm : Measurable (fun x : E => β • x) := by fun_prop
  refine ⟨Measure.isProbabilityMeasure_map hm.aemeasurable, fun h => ?_⟩
  have hi : Measurable (fun z : E => ⟪z, h⟫_ℝ) := by fun_prop
  rw [Measure.map_map hi hm]
  have e : (fun z : E => ⟪z, h⟫_ℝ) ∘ (fun x => β • x) = fun x => ⟪β • h, x⟫_ℝ := by
    funext x; simp [real_inner_smul_left, real_inner_smul_right, real_inner_comm]
  rw [e, std_map_inner]
  congr 2
  rw [ContinuousLinearMap.smul_apply, ContinuousLinearMap.id_apply, real_inner_smul_right,
    real_inner_self_eq_norm_sq, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]

lemma std_sq_norm :
    ∫ x, ‖x‖ ^ 2 ∂(stdGaussian E) = Module.finrank ℝ E := by
  let b := stdOrthonormalBasis ℝ E
  have hint : ∀ i, Integrable (fun x : E => ⟪b i, x⟫_ℝ ^ 2) (stdGaussian E) := by
    intro i
    have := (IsGaussian.memLp_two_id (μ := stdGaussian E)).continuousLinearMap_comp (innerSL ℝ (b i))
    simpa [innerSL_apply_apply] using this.integrable_sq
  have e1 : (fun x : E => ‖x‖ ^ 2) = fun x => ∑ i, ⟪b i, x⟫_ℝ ^ 2 := by
    funext x; rw [b.sum_sq_inner_right]
  rw [e1, integral_finset_sum _ (fun i _ => hint i)]
  have e2 : ∀ i, ∫ x, ⟪b i, x⟫_ℝ ^ 2 ∂(stdGaussian E) = 1 := by
    intro i
    have hv := variance_dual_stdGaussian (E := E) (innerSL ℝ (b i))
    rw [innerSL_apply_norm, b.orthonormal.1 i, one_pow] at hv
    rw [variance_of_integral_eq_zero (innerSL ℝ (b i)).continuous.measurable.aemeasurable
      (integral_strongDual_stdGaussian _)] at hv
    simpa [innerSL_apply_apply] using hv
  simp only [e2, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]

end StdGauss

section Rot

lemma bil {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    (ρ : Measure E) (hf2 : Integrable (fun x : E => ‖x‖ ^ 2) ρ) (u v : E) :
    ⟪u, (∫ x, outer x x ∂ρ) v⟫_ℝ = ∫ x, ⟪u, x⟫_ℝ * ⟪v, x⟫_ℝ ∂ρ := by
  have hint : Integrable (fun x : E => outer x x) ρ := by
    have hm : AEStronglyMeasurable (fun x : E => outer x x) ρ :=
      (continuous_outer.comp (continuous_id.prodMk continuous_id)).aestronglyMeasurable
    refine hf2.mono' hm (Filter.Eventually.of_forall fun x => ?_)
    exact (norm_outer_le _ _).trans (by rw [sq])
  rw [ContinuousLinearMap.integral_apply hint]
  have hi : Integrable (fun x : E => outer x x v) ρ :=
    (ContinuousLinearMap.apply ℝ E v).integrable_comp hint
  rw [← integral_inner hi]
  congr 1; funext x
  rw [outer_apply', inner_smul_right, real_inner_comm v x, mul_comm]

lemma rotate {m : ℕ} (ρ : Measure (EuclideanSpace ℝ (Fin m)))
    (hf2 : Integrable (fun x : EuclideanSpace ℝ (Fin m) => ‖x‖ ^ 2) ρ) :
    ∃ U : EuclideanSpace ℝ (Fin m) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin m),
      (∀ i j : Fin m, i ≠ j → ∫ x, (U x) i * (U x) j ∂ρ = 0) ∧
      (∀ i j : Fin m, i ≤ j → ∫ x, (U x) j ^ 2 ∂ρ ≤ ∫ x, (U x) i ^ 2 ∂ρ) := by
  set Sg := ∫ x, outer x x ∂ρ
  have hT : (Sg : EuclideanSpace ℝ (Fin m) →ₗ[ℝ] EuclideanSpace ℝ (Fin m)).IsSymmetric := by
    intro u v
    simp only [ContinuousLinearMap.coe_coe]
    rw [real_inner_comm, bil ρ hf2, bil ρ hf2]
    congr 1; funext x; ring
  have hn : Module.finrank ℝ (EuclideanSpace ℝ (Fin m)) = m := finrank_euclideanSpace_fin
  let b := hT.eigenvectorBasis hn
  refine ⟨b.repr, ?_, ?_⟩
  · have key : ∀ i j, ∫ x, (b.repr x) i * (b.repr x) j ∂ρ =
        (hT.eigenvalues hn j) * ⟪b i, b j⟫_ℝ := by
      intro i j
      simp only [b.repr_apply_apply]
      rw [← bil ρ hf2]
      have := hT.apply_eigenvectorBasis hn j
      simp only [ContinuousLinearMap.coe_coe] at this
      rw [this, real_inner_smul_right]; simp [b]
    intro i j hij
    rw [key, b.orthonormal.2 hij, mul_zero]
  · have key : ∀ i, ∫ x, (b.repr x) i ^ 2 ∂ρ = hT.eigenvalues hn i := by
      intro i
      simp only [b.repr_apply_apply, sq]
      rw [← bil ρ hf2]
      have := hT.apply_eigenvectorBasis hn i
      simp only [ContinuousLinearMap.coe_coe] at this
      rw [this, real_inner_smul_right, real_inner_self_eq_norm_sq, b.orthonormal.1 i]; simp
    intro i j hij
    rw [key, key]
    exact hT.eigenvalues_antitone hn hij

end Rot

section Arith

lemma radius_bound {c2 m τ L : ℝ} (hc2 : 0 < c2) (hm : 1 ≤ m) (hτ : 0 < τ) (hL : 1 ≤ L) :
    Real.sqrt (m * (c2 * m ^ 3 * τ ^ 2 * L)) +
        (2 + Real.sqrt (2 * L)) * Real.sqrt (c2 * m ^ 3 * τ ^ 2 * L) ≤
      5 * Real.sqrt c2 * m ^ 2 * τ * L := by
  set s := Real.sqrt c2 with hs
  set q := Real.sqrt m with hq
  set l := Real.sqrt L with hl
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hq1 : 1 ≤ q := by rw [hq, Real.one_le_sqrt]; exact hm
  have hl1 : 1 ≤ l := by rw [hl, Real.one_le_sqrt]; exact hL
  have ec : c2 = s ^ 2 := (Real.sq_sqrt hc2.le).symm
  have em : m = q ^ 2 := (Real.sq_sqrt (by linarith)).symm
  have eL : L = l ^ 2 := (Real.sq_sqrt (by linarith)).symm
  have e1 : c2 * m ^ 3 * τ ^ 2 * L = (s * q ^ 3 * τ * l) ^ 2 := by rw [ec, em, eL]; ring
  have e2 : m * (c2 * m ^ 3 * τ ^ 2 * L) = (s * q ^ 4 * τ * l) ^ 2 := by rw [ec, em, eL]; ring
  have e3 : Real.sqrt (2 * L) = Real.sqrt 2 * l := by
    rw [Real.sqrt_mul (by norm_num)]
  have h2 : Real.sqrt 2 ≤ 2 := by
    rw [Real.sqrt_le_left (by norm_num)]; norm_num
  have hq0 : 0 ≤ q := by linarith
  have hl0 : 0 ≤ l := by linarith
  rw [e2, e1, Real.sqrt_sq (by positivity), Real.sqrt_sq (by positivity), e3]
  rw [em, eL]
  have hA : 0 ≤ s * τ := mul_nonneg hs0 hτ.le
  have k1 : q ^ 4 * l ≤ q ^ 4 * l ^ 2 := by
    have : l ≤ l ^ 2 := by nlinarith
    exact mul_le_mul_of_nonneg_left this (by positivity)
  have k2 : 2 * (q ^ 3 * l) ≤ 2 * (q ^ 4 * l ^ 2) := by
    have h3 : q ^ 3 ≤ q ^ 4 := by
      have := pow_le_pow_right₀ hq1 (show 3 ≤ 4 by norm_num); exact this
    have h4 : l ≤ l ^ 2 := by nlinarith
    have : q ^ 3 * l ≤ q ^ 4 * l ^ 2 := mul_le_mul h3 h4 hl0 (by positivity)
    linarith
  have k3 : Real.sqrt 2 * l * (q ^ 3 * l) ≤ 2 * (q ^ 4 * l ^ 2) := by
    have h3 : q ^ 3 ≤ q ^ 4 := pow_le_pow_right₀ hq1 (show 3 ≤ 4 by norm_num)
    have : Real.sqrt 2 * l * (q ^ 3 * l) = Real.sqrt 2 * (q ^ 3 * l ^ 2) := by ring
    rw [this]
    have h5 : q ^ 3 * l ^ 2 ≤ q ^ 4 * l ^ 2 := mul_le_mul_of_nonneg_right h3 (by positivity)
    exact mul_le_mul h2 h5 (by positivity) (by norm_num)
  have key : q ^ 4 * l + (2 + Real.sqrt 2 * l) * (q ^ 3 * l) ≤ 5 * (q ^ 4 * l ^ 2) := by
    nlinarith
  calc s * q ^ 4 * τ * l + (2 + Real.sqrt 2 * l) * (s * q ^ 3 * τ * l)
      = (s * τ) * (q ^ 4 * l + (2 + Real.sqrt 2 * l) * (q ^ 3 * l)) := by ring
    _ ≤ (s * τ) * (5 * (q ^ 4 * l ^ 2)) := mul_le_mul_of_nonneg_left key hA
    _ = 5 * s * (q ^ 2) ^ 2 * τ * l ^ 2 := by ring

end Arith

lemma meas_le_one {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] (μ : Measure α)
    [IsProbabilityMeasure μ] (f : α → β) (hf : Measurable f) (S : Set β) :
    ((μ.map f) S).toReal ≤ 1 := by
  haveI := Measure.isProbabilityMeasure_map (μ := μ) hf.aemeasurable
  exact (measureReal_def (μ.map f) S) ▸ measureReal_le_one

lemma pre_cth_iso {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (U : E ≃ₗᵢ[ℝ] E) (R : ℝ) (F : Set E) :
    (U : E → E) ⁻¹' Metric.cthickening R (U '' F) = Metric.cthickening R F := by
  ext x
  simp only [Set.mem_preimage, Metric.mem_cthickening_iff]
  rw [Metric.infEDist_image U.isometry]

end UniformKIV.ZP7

set_option maxHeartbeats 1000000 in
open UniformKIV.ZP7 in
theorem solution :
    ∃ C : ℝ, 0 < C ∧ ∀ (m : ℕ) (ρ : Measure (EuclideanSpace ℝ (Fin m)))
      [IsProbabilityMeasure ρ] (a : ℝ), 0 < a → (∀ᵐ x ∂ρ, ‖x‖ ≤ a) → ∫ x, x ∂ρ = 0 →
      ∀ ν : Measure (EuclideanSpace ℝ (Fin m)), IsGaussianWithCov ν (∫ x, outer x x ∂ρ) →
      ∀ n : ℕ, 1 ≤ n → ∀ F : Set (EuclideanSpace ℝ (Fin m)), IsClosed F →
        (((Measure.pi (fun _ : Fin n => ρ)).map
            (fun x : Fin n → EuclideanSpace ℝ (Fin m) => (Real.sqrt n)⁻¹ • ∑ i, x i)) F).toReal ≤
          (ν (Metric.cthickening (C * (m : ℝ) ^ 2 * (a / Real.sqrt n) *
              (|Real.log (a / Real.sqrt n)| + 1)) F)).toReal +
            C * (m : ℝ) ^ 2 * (a / Real.sqrt n) * (|Real.log (a / Real.sqrt n)| + 1) := by
  obtain ⟨c1, c2, c3, c4, hc1, hc2, hc3, hc4, h72⟩ := UniformKIV.zaitsev_lemma_7_2
  refine ⟨10 * Real.sqrt c2 + c3 + c4 + 1 / c1 + 3, by positivity, ?_⟩
  intro m ρ _ a ha hb hmean ν hν n hn F hF
  have hν1 := hν.1
  have hnr : (0 : ℝ) < Real.sqrt n := Real.sqrt_pos.2 (by exact_mod_cast hn)
  have hτpos : 0 < a / Real.sqrt n := div_pos ha hnr
  have hSmeas : Measurable (fun x : Fin n → EuclideanSpace ℝ (Fin m) => (Real.sqrt n)⁻¹ • ∑ i, x i) :=
    (by fun_prop : Continuous (fun x : Fin n → EuclideanSpace ℝ (Fin m) =>
      (Real.sqrt n)⁻¹ • ∑ i, x i)).measurable
  have hLHS1 := meas_le_one (Measure.pi (fun _ : Fin n => ρ)) _ hSmeas F
  have hν0 : ∀ S, 0 ≤ (ν S).toReal := fun S => ENNReal.toReal_nonneg
  rcases Nat.eq_zero_or_pos m with hm0 | hmpos
  · subst hm0
    simp only [Nat.cast_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
      zero_mul, Metric.cthickening_zero, hF.closure_eq, add_zero]
    by_cases hFe : F = ∅
    · simp [hFe]
    · obtain ⟨x, hx⟩ := Set.nonempty_iff_ne_empty.2 hFe
      have hFu : F = Set.univ := Set.eq_univ_of_forall fun y => by
        have : y = x := by ext i; exact i.elim0
        rw [this]; exact hx
      rw [hFu] at hLHS1 ⊢
      rw [measure_univ (μ := ν), ENNReal.toReal_one]; exact hLHS1
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hmpos
  have hm2 : (1 : ℝ) ≤ (m : ℝ) ^ 2 := by nlinarith
  have hmm : (m : ℝ) ≤ (m : ℝ) ^ 2 := by nlinarith
  set τ := a / Real.sqrt n with hτ
  set L := |Real.log τ| with hL
  have hL0 : 0 ≤ L := abs_nonneg _
  set C := 10 * Real.sqrt c2 + c3 + c4 + 1 / c1 + 3 with hC
  have hC1 : 1 / c1 ≤ C := by have := Real.sqrt_nonneg c2; rw [hC]; linarith
  have hC3 : 3 ≤ C := by have := Real.sqrt_nonneg c2; have := one_div_pos.2 hc1; rw [hC]; linarith
  have hεC : C * (m : ℝ) ^ 2 * τ ≤ C * (m : ℝ) ^ 2 * τ * (L + 1) := by
    have : 0 ≤ C * (m : ℝ) ^ 2 * τ := by positivity
    nlinarith
  by_cases hbig : c1 / m < τ ∨ Real.exp (-1) < τ
  · have h1 : 1 ≤ C * (m : ℝ) ^ 2 * τ * (L + 1) := by
      refine le_trans ?_ hεC
      rcases hbig with h | h
      · have hcm : c1 < τ * m := by rwa [div_lt_iff₀ (by linarith)] at h
        have k1 : 1 ≤ (1 / c1) * ((m : ℝ) ^ 2 * τ) := by
          rw [one_div, ← div_eq_inv_mul, le_div_iff₀ hc1]; nlinarith
        have k2 : (1 / c1) * ((m : ℝ) ^ 2 * τ) ≤ C * ((m : ℝ) ^ 2 * τ) :=
          mul_le_mul_of_nonneg_right hC1 (by positivity)
        linarith
      · have he : 1 < 3 * Real.exp (-1) := by
          rw [Real.exp_neg]
          have := Real.exp_one_lt_d9
          rw [← div_eq_mul_inv, lt_div_iff₀ (Real.exp_pos 1)]; linarith
        have k1 : 3 * Real.exp (-1) ≤ C * ((m : ℝ) ^ 2 * τ) := by
          have : Real.exp (-1) ≤ (m : ℝ) ^ 2 * τ := by nlinarith
          exact mul_le_mul hC3 this (Real.exp_pos _).le (by linarith)
        linarith
    have := hν0 (Metric.cthickening (C * (m : ℝ) ^ 2 * τ * (L + 1)) F)
    linarith
  push Not at hbig
  obtain ⟨hsm1, hsm2⟩ := hbig
  have hLge : 1 ≤ L := by
    have hlog : Real.log τ ≤ -1 := by
      calc Real.log τ ≤ Real.log (Real.exp (-1)) := Real.log_le_log hτpos hsm2
        _ = -1 := Real.log_exp _
    rw [hL, abs_of_neg (by linarith)]; linarith
  have hτ1 : τ < 1 := lt_of_le_of_lt hsm2 (by rw [Real.exp_lt_one_iff]; norm_num)
  -- rotation
  have hint := bdd_int ρ hb
  obtain ⟨U, hUoff, hUdiag⟩ := rotate ρ hint.2
  set Uc : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m) :=
    U.toContinuousLinearEquiv.toContinuousLinearMap with hUc
  have hUcx : ∀ x, Uc x = U x := fun x => rfl
  set ρ' := ρ.map Uc with hρ'
  haveI : IsProbabilityMeasure ρ' := Measure.isProbabilityMeasure_map Uc.measurable.aemeasurable
  have hb' : ∀ᵐ y ∂ρ', ‖y‖ ≤ 1 * a :=
    map_bdd ρ Uc Uc.continuous hb (fun x => by rw [hUcx, U.norm_map, one_mul]) zero_le_one
  have hb'' : ∀ᵐ y ∂ρ', ‖y‖ ≤ a := hb'.mono fun y hy => by linarith
  have hmean' : ∫ y, y ∂ρ' = 0 := map_mean ρ Uc hint.1 hmean
  have hcoord : ∀ i j : Fin m, ∫ y, y i * y j ∂ρ' = ∫ x, (U x) i * (U x) j ∂ρ := by
    intro i j
    rw [hρ', integral_map Uc.measurable.aemeasurable
      (by fun_prop : Continuous fun y : EuclideanSpace ℝ (Fin m) => y i * y j).aestronglyMeasurable]
    rfl
  have hoff' : ∀ i j : Fin m, i ≠ j → ∫ y, y i * y j ∂ρ' = 0 := fun i j hij => by
    rw [hcoord]; exact hUoff i j hij
  have hdiag' : ∀ i j : Fin m, i ≤ j → ∫ y, y j ^ 2 ∂ρ' ≤ ∫ y, y i ^ 2 ∂ρ' := fun i j hij => by
    have e : ∀ l : Fin m, ∫ y, y l ^ 2 ∂ρ' = ∫ x, (U x) l ^ 2 ∂ρ := fun l => by
      have := hcoord l l; simp only [← sq] at this; exact this
    rw [e, e]; exact hUdiag i j hij
  have hν' : IsGaussianWithCov (ν.map Uc) (∫ y, outer y y ∂ρ') := by
    rw [hρ', map_cov]
    exact gauss_map ρ (fun x => x) aestronglyMeasurable_id hint.2 ν hν Uc
  haveI : IsProbabilityMeasure (ν.map Uc) := hν'.1
  -- smoothing parameters
  set β := Real.sqrt (c2 * (m : ℝ) ^ 3 * τ ^ 2 * L) with hβ
  have hβ0 : 0 ≤ β := Real.sqrt_nonneg _
  have hβ2 : β ^ 2 = c2 * (m : ℝ) ^ 3 * τ ^ 2 * L := Real.sq_sqrt (by positivity)
  set γ := stdGaussian (EuclideanSpace ℝ (Fin m)) with hγ
  set r := Real.sqrt (m * β ^ 2) + (2 + Real.sqrt (2 * Real.log (1 / τ))) * β with hr
  have hlog1 : Real.log (1 / τ) = L := by
    rw [one_div, Real.log_inv, hL, abs_of_neg]
    have : Real.log τ ≤ -1 := by
      calc Real.log τ ≤ Real.log (Real.exp (-1)) := Real.log_le_log hτpos hsm2
        _ = -1 := Real.log_exp _
    linarith
  have hr_le : r ≤ 5 * Real.sqrt c2 * (m : ℝ) ^ 2 * τ * L := by
    rw [hr, hlog1, hβ2, hβ]
    exact radius_bound hc2 hm1 hτpos hLge
  have hr0 : 0 ≤ r := by positivity
  -- Gaussian tail of β W
  have htail : (γ {w | r < ‖β • w‖}).toReal ≤ τ := by
    have hmeasT : MeasurableSet {z : EuclideanSpace ℝ (Fin m) | r < ‖z‖} :=
      measurableSet_lt measurable_const measurable_norm
    have hsm : Measurable (fun x : EuclideanSpace ℝ (Fin m) => β • x) := by fun_prop
    have e : γ {w | r < ‖β • w‖} = (γ.map (fun x => β • x)) {z | r < ‖z‖} := by
      rw [Measure.map_apply hsm hmeasT]; rfl
    rw [e]
    have hsq : ∫ z, ‖z‖ ^ 2 ∂(γ.map (fun x => β • x)) ≤ m * β ^ 2 := by
      rw [integral_map hsm.aemeasurable (by fun_prop : Continuous fun z :
        EuclideanSpace ℝ (Fin m) => ‖z‖ ^ 2).aestronglyMeasurable]
      have : (fun x : EuclideanSpace ℝ (Fin m) => ‖β • x‖ ^ 2) = fun x => β ^ 2 * ‖x‖ ^ 2 := by
        funext x; rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
      rw [this, integral_const_mul, hγ, std_sq_norm, finrank_euclideanSpace_fin]
      linarith
    have := gaussian_norm_upper_tail (γ.map (fun x => β • x)) ((β ^ 2) • ContinuousLinearMap.id ℝ _)
      (std_gauss_cov β) β (m * β ^ 2) hβ0 (fun h => by
        rw [ContinuousLinearMap.smul_apply, ContinuousLinearMap.id_apply, real_inner_smul_right,
          real_inner_self_eq_norm_sq]) hsq τ hτpos hτ1
    exact this
  -- rotated set and laws
  set X := (U : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)) '' F with hX
  have hXc : IsClosed X := U.toHomeomorph.isClosedMap F hF
  set Sm := fun x : Fin n → EuclideanSpace ℝ (Fin m) => (Real.sqrt n)⁻¹ • ∑ i, x i with hSm
  have hlaw : (Measure.pi fun _ : Fin n => ρ').map Sm =
      ((Measure.pi fun _ : Fin n => ρ).map Sm).map Uc := by
    rw [hρ', ← pi_map_eq ρ Uc Uc.measurable n, Measure.map_map hSmeas (by fun_prop),
      Measure.map_map Uc.measurable hSmeas]
    congr 1; funext x
    simp only [Function.comp, hSm, map_smul, map_sum]
  have hLHS : ((Measure.pi fun _ : Fin n => ρ).map Sm) F =
      ((Measure.pi fun _ : Fin n => ρ').map Sm) X := by
    rw [hlaw, Measure.map_apply Uc.measurable hXc.measurableSet]
    congr 1
    exact (Set.preimage_image_eq F U.injective).symm
  set μS := (Measure.pi fun _ : Fin n => ρ').map Sm with hμS
  haveI : IsProbabilityMeasure μS := Measure.isProbabilityMeasure_map hSmeas.aemeasurable
  have s1 := smooth_upper μS γ β r X hXc.measurableSet
  have hprod : (μS.prod γ).map (fun p => p.1 + β • p.2) =
      ((Measure.pi fun _ : Fin n => ρ').prod γ).map (fun p => Sm p.1 + β • p.2) := by
    have e : μS.prod γ = ((Measure.pi fun _ : Fin n => ρ').prod γ).map (Prod.map Sm id) := by
      rw [← Measure.map_prod_map _ _ hSmeas measurable_id, Measure.map_id]
    rw [e, Measure.map_map (by fun_prop) (hSmeas.prodMap measurable_id)]
    rfl
  rw [hprod] at s1
  set X' := Metric.cthickening r X with hX'
  set ε7 := c3 * (m : ℝ) * Real.sqrt m * τ * L with hε7
  have hε70 : 0 ≤ ε7 := by positivity
  set νs := ((ν.map Uc).prod γ).map (fun p => p.1 + β • p.2) with hνs
  have s2 : ((((Measure.pi fun _ : Fin n => ρ').prod γ).map (fun p => Sm p.1 + β • p.2)) X').toReal ≤
      (νs {y | ∃ u ∈ X', ∀ j, |y j - u j| ≤ ε7}).toReal + c4 * (m : ℝ) * τ :=
    h72 m ρ' a ha hb'' hmean' hoff' hdiag' (ν.map Uc) hν' n hn hsm1 hsm2 β (le_of_eq hβ2.symm)
      X' Metric.isClosed_cthickening
  set Y := Metric.cthickening (Real.sqrt m * ε7 + r) X with hY
  have hsub : {y | ∃ u ∈ X', ∀ j, |y j - u j| ≤ ε7} ⊆ Y :=
    (sup_nbhd_subset X' hε70).trans
      (Metric.cthickening_cthickening_subset (by positivity) hr0 X)
  have s3 : (νs {y | ∃ u ∈ X', ∀ j, |y j - u j| ≤ ε7}).toReal ≤ (νs Y).toReal :=
    ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono hsub)
  have s4 := smooth_lower (ν.map Uc) γ β r Y Metric.isClosed_cthickening.measurableSet
  set R := r + (Real.sqrt m * ε7 + r) with hR
  have s5 : ((ν.map Uc) (Metric.cthickening r Y)).toReal ≤
      ((ν.map Uc) (Metric.cthickening R X)).toReal :=
    ENNReal.toReal_mono (measure_ne_top _ _)
      (measure_mono (Metric.cthickening_cthickening_subset hr0 (by positivity) X))
  have s6 : (ν.map Uc) (Metric.cthickening R X) = ν (Metric.cthickening R F) := by
    rw [Measure.map_apply Uc.measurable Metric.isClosed_cthickening.measurableSet]
    exact congrArg ν (pre_cth_iso U R F)
  -- arithmetic
  have hsq : Real.sqrt m * ε7 = c3 * (m : ℝ) ^ 2 * τ * L := by
    rw [hε7]
    have := Real.mul_self_sqrt (show (0 : ℝ) ≤ m by linarith)
    calc Real.sqrt m * (c3 * m * Real.sqrt m * τ * L)
        = c3 * m * (Real.sqrt m * Real.sqrt m) * τ * L := by ring
      _ = c3 * (m : ℝ) ^ 2 * τ * L := by rw [this]; ring
  have hmτL : 0 ≤ (m : ℝ) ^ 2 * τ * L := by positivity
  have hRle : R ≤ C * (m : ℝ) ^ 2 * τ * (L + 1) := by
    have hcoef : 10 * Real.sqrt c2 + c3 ≤ C := by
      have := one_div_pos.2 hc1; rw [hC]; linarith
    have k1 : R ≤ (10 * Real.sqrt c2 + c3) * ((m : ℝ) ^ 2 * τ * L) := by
      rw [hR, hsq]; nlinarith
    have k2 : (10 * Real.sqrt c2 + c3) * ((m : ℝ) ^ 2 * τ * L) ≤ C * ((m : ℝ) ^ 2 * τ * L) :=
      mul_le_mul_of_nonneg_right hcoef hmτL
    have k3 : C * ((m : ℝ) ^ 2 * τ * L) ≤ C * (m : ℝ) ^ 2 * τ * (L + 1) := by
      have : 0 ≤ C * (m : ℝ) ^ 2 * τ := by positivity
      nlinarith
    linarith
  have s7 : (ν (Metric.cthickening R F)).toReal ≤
      (ν (Metric.cthickening (C * (m : ℝ) ^ 2 * τ * (L + 1)) F)).toReal :=
    ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono (Metric.cthickening_mono hRle F))
  have herr : 2 * τ + c4 * (m : ℝ) * τ ≤ C * (m : ℝ) ^ 2 * τ * (L + 1) := by
    have hcoef : 2 + c4 ≤ C := by
      have := one_div_pos.2 hc1; have := Real.sqrt_nonneg c2; rw [hC]; linarith
    have k1 : 2 * τ + c4 * (m : ℝ) * τ ≤ (2 + c4) * ((m : ℝ) ^ 2 * τ) := by
      have a1 : τ ≤ (m : ℝ) ^ 2 * τ := le_mul_of_one_le_left hτpos.le hm2
      have a2 : (m : ℝ) * τ ≤ (m : ℝ) ^ 2 * τ := mul_le_mul_of_nonneg_right hmm hτpos.le
      have a3 : c4 * ((m : ℝ) * τ) ≤ c4 * ((m : ℝ) ^ 2 * τ) := mul_le_mul_of_nonneg_left a2 hc4.le
      have : c4 * (m : ℝ) * τ = c4 * ((m : ℝ) * τ) := by ring
      nlinarith
    have k2 : (2 + c4) * ((m : ℝ) ^ 2 * τ) ≤ C * ((m : ℝ) ^ 2 * τ) :=
      mul_le_mul_of_nonneg_right hcoef (by positivity)
    linarith
  rw [hLHS, ← s6] at *
  rw [s6] at s5
  linarith
