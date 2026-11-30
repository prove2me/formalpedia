-- Prove2me | solution 1 for ContrastiveDuality.sphere_inner_mean_var
-- status  : ACCEPTED   (prove)
-- author  : @Xeroth
-- created : 2026-11-28T16:39:03.598049+00:00
-- url     : https://prove2.me/submissions/37d55720-c2d4-447b-a838-70cf9fed212c

import Mathlib
import Definitions.hex_54.hex_90.Def_ContrastiveDuality_Basic

open MeasureTheory ProbabilityTheory Matrix

namespace ContrastiveDuality

theorem _root_.solution {M : ℕ} (hM : 1 ≤ M) {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (X Y : Ω → EuclideanSpace ℝ (Fin M))
    (hX : Measurable X) (hY : Measurable Y)
    (hXlaw : P.map X = uniformSphere M) (hYlaw : P.map Y = uniformSphere M)
    (hXY : IndepFun X Y P) :
    ∫ ω, inner ℝ (X ω) (Y ω) ∂P = 0 ∧
      variance (fun ω => inner ℝ (X ω) (Y ω)) P = 1 / (M : ℝ) := by
  classical
  let E := EuclideanSpace ℝ (Fin M)
  have hs : ∀ᵐ z ∂uniformSphere M, ‖z‖ = 1 := by
    unfold uniformSphere
    apply Measure.ae_smul_measure
    apply (ae_map_iff measurable_subtype_coe.aemeasurable
      (measurableSet_eq_fun continuous_norm.measurable measurable_const)).2
    exact Filter.Eventually.of_forall fun z => by simp [Metric.mem_sphere]
  have hint (Z : Ω → E) (hz : Measurable Z) (hl : P.map Z = uniformSphere M) :
      Integrable Z P := by
    apply Integrable.of_bound hz.aestronglyMeasurable 1
    filter_upwards [ae_of_ae_map hz.aemeasurable (hl ▸ hs)] with ω hω
    exact hω.le
  have hm : (∫ ω, inner ℝ (X ω) (Y ω) ∂P) =
      inner ℝ (∫ ω, X ω ∂P) (∫ ω, Y ω ∂P) :=
    hXY.integral_bilin (hint X hX hXlaw) (hint Y hY hYlaw) (innerSL ℝ)
  have hrot (T : E ≃ₗᵢ[ℝ] E) : MeasurePreserving T (uniformSphere M) (uniformSphere M) := by
    refine ⟨T.continuous.measurable, ?_⟩
    ext s hsm
    rw [Measure.map_apply T.continuous.measurable hsm]
    unfold uniformSphere
    simp only [Measure.smul_apply, Measure.map_apply measurable_subtype_coe hsm,
      Measure.map_apply measurable_subtype_coe (T.continuous.measurable hsm)]
    congr 1
    rw [Measure.toSphere_apply' _ (measurable_subtype_coe (T.continuous.measurable hsm)),
      Measure.toSphere_apply' _ (measurable_subtype_coe hsm)]
    congr 1
    refine Eq.trans ?_ (T.measurePreserving.measure_preimage_emb T.toHomeomorph.measurableEmbedding _)
    apply congrArg (volume : Measure E)
    ext x
    constructor
    · rintro ⟨a, ha, _, ⟨z, hz, rfl⟩, rfl⟩
      exact ⟨a, ha, T z, ⟨⟨T z, by rw [Metric.mem_sphere, dist_zero_right, T.norm_map]; exact mem_sphere_zero_iff_norm.mp z.property⟩, hz, rfl⟩,
        (T.map_smul a z).symm⟩
    · rintro ⟨a, ha, _, ⟨z, hz, rfl⟩, he⟩
      refine ⟨a, ha, T.symm z, ⟨⟨T.symm z, by rw [Metric.mem_sphere, dist_zero_right, T.symm.norm_map]; exact mem_sphere_zero_iff_norm.mp z.property⟩,
        by simpa using hz, rfl⟩, T.injective ?_⟩
      simpa using he
  have hzero : (∫ ω, X ω ∂P) = 0 := by
    have he := (hrot (LinearIsometryEquiv.neg ℝ)).integral_comp
      (LinearIsometryEquiv.neg ℝ (E := E)).toHomeomorph.measurableEmbedding (fun z : E => z)
    change (∫ z, -z ∂uniformSphere M) = ∫ z, z ∂uniformSphere M at he
    rw [integral_neg] at he
    have he' : (∫ z, z ∂uniformSphere M) = 0 := by
      have hh := congrArg (fun v : E => v + ∫ z, z ∂uniformSphere M) he
      simp only [neg_add_cancel] at hh
      apply smul_right_injective E (by norm_num : (2 : ℝ) ≠ 0)
      simpa only [two_smul, add_zero] using hh.symm
    calc
      _ = ∫ z, z ∂P.map X := (integral_map hX.aemeasurable (f := fun z : E => z) (by fun_prop)).symm
      _ = 0 := hXlaw ▸ he'
  rw [hm, hzero, inner_zero_left]
  refine ⟨rfl, ?_⟩
  let μ := uniformSphere M
  have : IsProbabilityMeasure μ := by
    change IsProbabilityMeasure (uniformSphere M)
    rw [← hXlaw]
    exact Measure.isProbabilityMeasure_map hX.aemeasurable
  have hc (c : ℝ) : (∫ _ : EuclideanSpace ℝ (Fin M), c ∂μ) = c := by
    simp [MeasureTheory.integral_const, measureReal_def]
  let q (v : E) := ∫ z, inner ℝ v z ^ 2 ∂μ
  have heq (v w : E) (h : ‖v‖ = ‖w‖) : q v = q w := by
    let T := (Submodule.span ℝ {v - w})ᗮ.reflection
    have ht : T v = w := Submodule.reflection_sub h
    have hr := (hrot T).integral_comp T.toHomeomorph.measurableEmbedding
      (fun z : E => inner ℝ w z ^ 2)
    simpa [q, ← ht, T.inner_map_map] using hr
  let b := EuclideanSpace.basisFun (𝕜 := ℝ) (ι := Fin M)
  have hunit (v : E) (hv : ‖v‖ = 1) : q v = 1 / (M : ℝ) := by
    have hsum : ∑ i, q (b i) = 1 := by
      unfold q
      rw [← integral_finsetSum]
      · calc
          _ = ∫ _ : E, (1 : ℝ) ∂μ := integral_congr_ae (by
            filter_upwards [hs] with z hz
            simp [b.sum_sq_inner_right, hz])
          _ = 1 := hc 1
      · intro i _
        apply Integrable.of_bound (by fun_prop) 1
        filter_upwards [hs] with z hz
        have hb : ‖inner ℝ (b i) z‖ ≤ 1 := by
          simpa [b.orthonormal.norm_eq_one i, hz] using norm_inner_le_norm (𝕜 := ℝ) (b i) z
        rw [norm_pow]
        simpa using pow_le_pow_left₀ (norm_nonneg _) hb 2
    have hi (i : Fin M) : q (b i) = q v :=
      heq _ _ ((b.orthonormal.norm_eq_one i).trans hv.symm)
    simp only [hi, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
    apply (eq_div_iff (by positivity : (M : ℝ) ≠ 0)).2
    linarith
  let f : E × E → ℝ := fun p => inner ℝ p.1 p.2 ^ 2
  have hj := hXY.map_prod_eq_prod_map_map hX.aemeasurable hY.aemeasurable
  rw [hXlaw, hYlaw] at hj
  have hpair : Integrable f (μ.prod μ) := by
    apply Integrable.of_bound (by dsimp [f]; fun_prop) 1
    filter_upwards [(Measure.quasiMeasurePreserving_fst (μ := μ) (ν := μ)).tendsto_ae.eventually hs,
      (Measure.quasiMeasurePreserving_snd (μ := μ) (ν := μ)).tendsto_ae.eventually hs] with p hp hq
    change ‖p.1‖ = 1 at hp
    change ‖p.2‖ = 1 at hq
    have hb : ‖inner ℝ p.1 p.2‖ ≤ 1 := by simpa [hp, hq] using norm_inner_le_norm (𝕜 := ℝ) p.1 p.2
    simpa [f, norm_pow] using pow_le_pow_left₀ (norm_nonneg _) hb 2
  rw [variance_eq_integral (by fun_prop), hm, hzero, inner_zero_left]
  simp only [sub_zero]
  change (∫ ω, f (X ω, Y ω) ∂P) = _
  rw [← integral_map (hX.prodMk hY).aemeasurable (f := f) (by dsimp [f]; fun_prop), hj]
  rw [integral_prod f hpair]
  calc
    _ = ∫ _ : E, 1 / (M : ℝ) ∂μ := integral_congr_ae (hs.mono hunit)
    _ = _ := hc _

end ContrastiveDuality
