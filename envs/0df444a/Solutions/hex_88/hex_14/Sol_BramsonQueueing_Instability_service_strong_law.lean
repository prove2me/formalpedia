-- Prove2me | solution 1 for BramsonQueueing.Instability.service_strong_law
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T03:16:18.716427+00:00
-- url     : https://prove2.me/submissions/9c1d0326-363a-45e1-9d15-9db47205b060

import Mathlib
import Definitions.hex_42.hex_0c.Def_BramsonQueueing_Instability_LuKumarPrimitives

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal

namespace BQ2_SSL
open BramsonQueueing.Instability

variable {Ω : Type*} [MeasureSpace Ω] [IsProbabilityMeasure (volume : Measure Ω)]
  {d : LuKumarParameters}

lemma tail (p : LuKumarPrimitives Ω d) (k : Fin 4) (n : ℕ) (x : ℝ) :
    ℙ {ω | x < p.V k n ω} = ENNReal.ofReal (Real.exp (-(max x 0) / d.m k)) := by
  rcases le_or_gt 0 x with hx | hx
  · rw [max_eq_left hx]; exact p.exponential k n x hx
  · rw [max_eq_right hx.le]
    simp only [neg_zero, zero_div, Real.exp_zero, ENNReal.ofReal_one]
    have hm : MeasurableSet {ω | x < p.V k n ω} :=
      measurableSet_lt measurable_const (p.service_measurable k n)
    have h0 : ∀ᵐ ω, x < p.V k n ω := by
      filter_upwards [p.service_positive] with ω h
      exact hx.trans (h k n)
    rw [ae_iff] at h0
    exact (prob_compl_eq_zero_iff hm).1 (by simpa [Set.compl_ofPred] using h0)

lemma map_Ioi (p : LuKumarPrimitives Ω d) (k : Fin 4) (n : ℕ) (x : ℝ) :
    (Measure.map (p.V k n) ℙ) (Ioi x) = ENNReal.ofReal (Real.exp (-(max x 0) / d.m k)) := by
  rw [Measure.map_apply (p.service_measurable k n) measurableSet_Ioi]
  exact tail p k n x

lemma identDistrib (p : LuKumarPrimitives Ω d) (k : Fin 4) (n : ℕ) :
    IdentDistrib (p.V k n) (p.V k 0) ℙ ℙ where
  aemeasurable_fst := (p.service_measurable k n).aemeasurable
  aemeasurable_snd := (p.service_measurable k 0).aemeasurable
  map_eq := by
    have : IsProbabilityMeasure (Measure.map (p.V k n) ℙ) :=
      Measure.isProbabilityMeasure_map (p.service_measurable k n).aemeasurable
    have : IsProbabilityMeasure (Measure.map (p.V k 0) ℙ) :=
      Measure.isProbabilityMeasure_map (p.service_measurable k 0).aemeasurable
    refine Measure.ext_of_Iic _ _ (fun a => ?_)
    rw [← compl_Ioi, prob_compl_eq_one_sub measurableSet_Ioi,
      prob_compl_eq_one_sub measurableSet_Ioi, map_Ioi, map_Ioi]

lemma lintegral_V (p : LuKumarPrimitives Ω d) (k : Fin 4) (n : ℕ) :
    ∫⁻ ω, ENNReal.ofReal (p.V k n ω) = ENNReal.ofReal (d.m k) := by
  have hm := d.m_pos k
  have hnn : 0 ≤ᵐ[ℙ] p.V k n := by
    filter_upwards [p.service_positive] with ω h using (h k n).le
  rw [lintegral_eq_lintegral_meas_lt ℙ hnn (p.service_measurable k n).aemeasurable]
  have h1 : ∫⁻ t in Ioi (0:ℝ), ℙ {a | t < p.V k n a}
      = ∫⁻ t in Ioi (0:ℝ), ENNReal.ofReal (Real.exp ((-(d.m k)⁻¹) * t)) := by
    refine setLIntegral_congr_fun measurableSet_Ioi (fun t ht => ?_)
    rw [tail, max_eq_left (le_of_lt ht)]
    congr 2; field_simp
  have hneg : -(d.m k)⁻¹ < 0 := by simp [hm]
  rw [h1, ← ofReal_integral_eq_lintegral_ofReal (integrableOn_exp_mul_Ioi hneg 0)
    (Eventually.of_forall (fun _ => (Real.exp_pos _).le)), integral_exp_mul_Ioi hneg 0]
  congr 1; field_simp; simp

lemma integrable_V (p : LuKumarPrimitives Ω d) (k : Fin 4) (n : ℕ) :
    Integrable (p.V k n) ℙ := by
  have hnn : 0 ≤ᵐ[ℙ] p.V k n := by
    filter_upwards [p.service_positive] with ω h using (h k n).le
  refine ⟨(p.service_measurable k n).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal hnn, lintegral_V]
  exact ENNReal.ofReal_lt_top

lemma integral_V (p : LuKumarPrimitives Ω d) (k : Fin 4) (n : ℕ) :
    ∫ ω, p.V k n ω = d.m k := by
  have hnn : 0 ≤ᵐ[ℙ] p.V k n := by
    filter_upwards [p.service_positive] with ω h using (h k n).le
  rw [integral_eq_lintegral_of_nonneg_ae hnn (p.service_measurable k n).aestronglyMeasurable,
    lintegral_V, ENNReal.toReal_ofReal (d.m_pos k).le]

lemma exp_atomless (p : LuKumarPrimitives Ω d) (k : Fin 4) (n : ℕ) (x : ℝ) :
    ℙ {ω | p.V k n ω = x} = 0 := by
  have hident := identDistrib p k n

  set μ := Measure.map (p.V k n) ℙ with hμ
  have : IsProbabilityMeasure μ :=
    Measure.isProbabilityMeasure_map (p.service_measurable k n).aemeasurable
  have hpre : ℙ {ω | p.V k n ω = x} = μ {x} := by
    rw [hμ, Measure.map_apply (p.service_measurable k n) (measurableSet_singleton x)]; rfl
  rw [hpre]

  have hcont : Continuous (fun y : ℝ => Real.exp (-(max y 0) / d.m k)) := by fun_prop
  have hlim : Tendsto (fun ε : ℝ => μ (Ioi (x - ε))) (nhdsWithin 0 (Ioi 0))
      (nhds (ENNReal.ofReal (Real.exp (-(max x 0) / d.m k)))) := by
    have : Tendsto (fun ε : ℝ => x - ε) (nhdsWithin 0 (Ioi 0)) (nhds x) := by
      have h : Tendsto (fun ε : ℝ => x - ε) (nhds 0) (nhds (x - 0)) :=
        (continuous_const.sub continuous_id).tendsto 0
      simpa using h.mono_left nhdsWithin_le_nhds
    have h2 := (ENNReal.continuous_ofReal.tendsto _).comp ((hcont.tendsto x).comp this)
    refine h2.congr (fun ε => ?_)
    simp only [Function.comp, hμ, map_Ioi]
  have hle : ∀ ε > 0, μ {x} ≤ μ (Ioi (x - ε)) - μ (Ioi x) := by
    intro ε hε
    rw [ENNReal.le_sub_iff_add_le_right (measure_ne_top _ _) (measure_mono (Ioi_subset_Ioi
      (by linarith)))]
    rw [← measure_union (by simp) measurableSet_Ioi]
    apply measure_mono
    intro y hy
    rcases hy with hy | hy
    · simp only [mem_singleton_iff] at hy; subst hy; simp; linarith
    · simp only [mem_Ioi] at hy ⊢; linarith
  have hlim2 : Tendsto (fun ε : ℝ => μ (Ioi (x - ε)) - μ (Ioi x)) (nhdsWithin 0 (Ioi 0))
      (nhds 0) := by
    have := ENNReal.Tendsto.sub hlim (tendsto_const_nhds (x := μ (Ioi x))) (Or.inr (measure_ne_top _ _))
    have e : ENNReal.ofReal (Real.exp (-(max x 0) / d.m k)) - μ (Ioi x) = 0 := by
      rw [hμ, map_Ioi, tsub_self]
    rwa [e] at this
  refine le_antisymm (ge_of_tendsto hlim2 ?_) bot_le
  filter_upwards [self_mem_nhdsWithin] with ε hε using hle ε hε

end BQ2_SSL

open BramsonQueueing.Instability in
theorem solution {Ω : Type*} [MeasureSpace Ω]
    [IsProbabilityMeasure (volume : Measure Ω)]
    {d : LuKumarParameters} (p : LuKumarPrimitives Ω d) (k : Fin 4) :
    ∀ᵐ ω, Tendsto (fun n : ℕ => serviceSum p k n ω / n) atTop (nhds (d.m k)) := by
  have hindep : Pairwise (Function.onFun (fun X Y => IndepFun X Y ℙ) (fun n : ℕ => p.V k n)) := by
    intro i j hij
    exact p.services_independent.indepFun (i := (k, i)) (j := (k, j)) (by simp [hij])
  have h := strong_law_ae (fun n : ℕ => p.V k n) (BQ2_SSL.integrable_V p k 0) hindep
    (fun i => BQ2_SSL.identDistrib p k i)
  rw [BQ2_SSL.integral_V p k 0] at h
  filter_upwards [h] with ω hω
  refine hω.congr (fun n => ?_)
  simp only [smul_eq_mul, serviceSum]
  rw [div_eq_inv_mul]
