-- Prove2me | solution 1 for MFIrrev.Equilibrium.stationary_means_exist
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-01T06:44:29.48115+00:00
-- url     : https://prove2.me/submissions/1a51d3b6-5d97-4f1b-ac4d-9dac600290a0
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Theorems.hex_32.hex_47.Thm_MFIrrev_Equilibrium_stationary_cdf_characterization
import Theorems.hex_df.hex_41.Thm_MFIrrev_Equilibrium_stationary_cdf_family
import Definitions.hex_91.hex_99.Def_MFIrrev_Equilibrium_StoppingProblem

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology Interval

namespace MFIrrevSME

open MFIrrev.Equilibrium

/-- Weak limits are unique. -/
lemma limitLaw_unique (m : Params) {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (S : Setting Ω)
    (x : ℝ) (i : Fin 2) (I : ℝ≥0 → Ω → ℝ) (μ μ' : Measure (ℝ × Fin 2))
    (h : HasLimitLaw m P S x i I μ) (h' : HasLimitLaw m P S x i I μ') : μ = μ' := by
  obtain ⟨hμ, hl⟩ := h
  obtain ⟨hμ', hl'⟩ := h'
  exact ext_of_forall_integral_eq_of_IsFiniteMeasure
    (fun f => tendsto_nhds_unique (hl f) (hl' f))

/-- The regime-`j` marginal of `μ` on the capacity axis. -/
noncomputable def marg (μ : Measure (ℝ × Fin 2)) (j : Fin 2) : Measure ℝ :=
  Measure.map Prod.fst (μ.restrict {z | z.2 = j})

lemma meas_set (j : Fin 2) : MeasurableSet {z : ℝ × Fin 2 | z.2 = j} :=
  measurable_snd (measurableSet_singleton j)

lemma marg_apply (μ : Measure (ℝ × Fin 2)) (j : Fin 2) (s : Set ℝ) (hs : MeasurableSet s) :
    marg μ j s = μ (s ×ˢ {j}) := by
  rw [marg, Measure.map_apply measurable_fst hs, Measure.restrict_apply (measurable_fst hs)]
  congr 1

lemma ite_eq_indicator (j : Fin 2) :
    (fun z : ℝ × Fin 2 => if z.2 = j then z.1 else 0) = {z | z.2 = j}.indicator Prod.fst := by
  ext z; simp [Set.indicator_apply]

lemma integrable_iff (μ : Measure (ℝ × Fin 2)) (j : Fin 2) :
    Integrable (fun z : ℝ × Fin 2 => if z.2 = j then z.1 else 0) μ ↔
      Integrable (fun y : ℝ => y) (marg μ j) := by
  rw [ite_eq_indicator, integrable_indicator_iff (meas_set j), marg,
    integrable_map_measure (g := fun y : ℝ => y) aestronglyMeasurable_id
      measurable_fst.aemeasurable]
  rfl

lemma integral_eq (μ : Measure (ℝ × Fin 2)) (j : Fin 2) :
    ∫ z, (if z.2 = j then z.1 else 0) ∂μ = ∫ y, y ∂(marg μ j) := by
  rw [ite_eq_indicator, integral_indicator (meas_set j), marg,
    integral_map (f := fun y : ℝ => y) measurable_fst.aemeasurable aestronglyMeasurable_id]

/-- Mean of a finite measure on `(0,∞)` from its CDF (layer-cake formula). -/
lemma mean_of_cdf (ν : Measure ℝ) [IsFiniteMeasure ν] (F : ℝ → ℝ) (L : ℝ)
    (hν0 : ν (Iic 0) = 0) (hF : ∀ y, 0 < y → ν (Iic y) = ENNReal.ofReal (F y))
    (hF0 : ∀ y, 0 ≤ F y) (hlim : Tendsto F atTop (𝓝 L))
    (hint : IntegrableOn (fun t => L - F t) (Ioi 0)) :
    Integrable (fun y : ℝ => y) ν ∧ ∫ y, y ∂ν = ∫ t in Ioi 0, (L - F t) := by
  -- total mass
  have huniv : ν univ = ENNReal.ofReal L := by
    have h1 : Tendsto (fun n : ℕ => ν (Iic (n : ℝ))) atTop (𝓝 (ν (⋃ n : ℕ, Iic (n : ℝ)))) :=
      tendsto_measure_iUnion_atTop (fun a b hab => Iic_subset_Iic.2 (by exact_mod_cast hab))
    have hU : (⋃ n : ℕ, Iic (n : ℝ)) = univ := by
      apply eq_univ_of_forall; intro y
      obtain ⟨n, hn⟩ := exists_nat_ge y
      exact mem_iUnion.2 ⟨n, hn⟩
    rw [hU] at h1
    have h2 : Tendsto (fun n : ℕ => ν (Iic (n : ℝ))) atTop (𝓝 (ENNReal.ofReal L)) := by
      have h3 : Tendsto (fun n : ℕ => ENNReal.ofReal (F n)) atTop (𝓝 (ENNReal.ofReal L)) :=
        (ENNReal.continuous_ofReal.tendsto L).comp (hlim.comp tendsto_natCast_atTop_atTop)
      apply h3.congr'
      filter_upwards [eventually_gt_atTop 0] with n hn
      rw [hF n (by exact_mod_cast hn)]
    exact tendsto_nhds_unique h1 h2
  have hL0 : 0 ≤ L := ge_of_tendsto' hlim hF0
  have hFL : ∀ t, 0 < t → F t ≤ L := by
    intro t ht
    have : ν (Iic t) ≤ ν univ := measure_mono (subset_univ _)
    rw [hF t ht, huniv] at this
    exact (ENNReal.ofReal_le_ofReal_iff hL0).1 this
  have hIoi : ∀ t, 0 < t → ν (Ioi t) = ENNReal.ofReal (L - F t) := by
    intro t ht
    rw [← compl_Iic, measure_compl measurableSet_Iic (measure_ne_top _ _), huniv, hF t ht,
      ENNReal.ofReal_sub _ (hF0 t)]
  have hpos : ∀ᵐ y ∂ν, 0 < y := by
    rw [ae_iff]
    have : {a : ℝ | ¬ 0 < a} = Iic 0 := by ext; simp
    rw [this, hν0]
  have hlc := lintegral_eq_lintegral_meas_lt ν (f := fun y : ℝ => y)
    (hpos.mono fun y hy => hy.le) aemeasurable_id
  have hlc2 : ∫⁻ t in Ioi 0, ν {a : ℝ | t < a} = ∫⁻ t in Ioi 0, ENNReal.ofReal (L - F t) := by
    apply setLIntegral_congr_fun measurableSet_Ioi
    intro t ht
    exact hIoi t ht
  have hnn : 0 ≤ᵐ[volume.restrict (Ioi 0)] fun t => L - F t := by
    rw [EventuallyLE, ae_restrict_iff' measurableSet_Ioi]
    exact Eventually.of_forall fun t ht => sub_nonneg.2 (hFL t ht)
  have hval : ∫⁻ y, ENNReal.ofReal y ∂ν = ENNReal.ofReal (∫ t in Ioi 0, (L - F t)) := by
    rw [hlc, hlc2, ofReal_integral_eq_lintegral_ofReal hint hnn]
  have hint' : Integrable (fun y : ℝ => y) ν := by
    refine ⟨aestronglyMeasurable_id, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (hpos.mono fun y hy => hy.le), hval]
    exact ENNReal.ofReal_lt_top
  refine ⟨hint', ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae (hpos.mono fun y hy => hy.le) aestronglyMeasurable_id,
    hval, ENNReal.toReal_ofReal (integral_nonneg_of_ae hnn)]


end MFIrrevSME

open MFIrrev.Equilibrium MFIrrevSME in
theorem solution (m : Params) (hδ : 0 < m.δ) (hσ : ∀ j, 0 < m.σ j) (hp : ∀ j, 0 < m.p j ∧ m.p j < 1)
    (hρ : 0 < m.ρ) (hc : 0 < m.c) (hκ : 0 < m.κ) (hφ : ∀ j, 0 < m.φ j) (hζ : ∀ j, 0 < m.ζ j)
    (hα0 : 0 < m.α) (hα1 : m.α < 1) (hφρδ : ∀ j, m.ρ + m.δ < m.φ j)
    (hA21 : 2 * max (m.σ 0 ^ 2) (m.σ 1 ^ 2) < m.ρ)
    (hpin : ∀ j, (m.ρ + m.δ) * m.κ < m.φ j)
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (S : Setting Ω) (hS : IsSetting m P S)
    (hθ : ∀ θ : ℝ, -1 ≤ θ → θ < 0 → phiBar m θ ≠ 0)
    (x : ℝ) (hx : 0 < x) (i : Fin 2) :
    ∃ Mf : (Fin 2 → ℝ) → (Fin 2 → ℝ),
      ContinuousOn Mf {a | ∀ j, 0 < a j} ∧
      ∀ a : Fin 2 → ℝ, (∀ j, 0 < a j) →
        ∃ μ : Measure (ℝ × Fin 2), HasLimitLaw m P S x i (barrier m S a x) μ ∧ ∀ j : Fin 2,
          Integrable (fun z : ℝ × Fin 2 => if z.2 = j then z.1 else 0) μ ∧
          ∫ z, (if z.2 = j then z.1 else 0) ∂μ = Mf a j := by
  obtain ⟨G, hG, hcont⟩ := stationary_cdf_family m hδ hσ hp hθ
  refine ⟨fun a j => ∫ y in Ioi 0, (piStat m j - G a (Real.log y) j), continuousOn_pi.2 hcont, ?_⟩
  intro a ha
  obtain ⟨mono, zero, cont, c1, c2, ode, lim, intg⟩ := hG a ha
  obtain ⟨μ, hμ, h0, hF⟩ := stationary_cdf_characterization m hδ hσ hp P S hS a ha x hx i
  have hcdf := hF (G a) mono zero cont c1 c2 ode lim
  refine ⟨μ, hμ, fun j => ?_⟩
  haveI := hμ.1
  haveI : IsFiniteMeasure (marg μ j) := by unfold marg; infer_instance
  have nonneg : ∀ z, 0 ≤ G a z j := fun z => by
    have h : G a (min z (Real.log (a j) - 1)) j ≤ G a z j :=
      mono j (show min z (Real.log (a j) - 1) ≤ z from min_le_left _ _)
    rw [zero j _ (lt_of_le_of_lt (min_le_right _ _) (by linarith))] at h
    exact h
  obtain ⟨hi, he⟩ := mean_of_cdf (marg μ j) (fun y => G a (Real.log y) j) (piStat m j)
    (by rw [marg_apply _ _ _ measurableSet_Iic, h0])
    (fun y hy => by rw [marg_apply _ _ _ measurableSet_Iic, hcdf y hy j])
    (fun y => nonneg _) ((lim j).comp Real.tendsto_log_atTop) (intg j)
  exact ⟨(integrable_iff μ j).2 hi, by rw [MFIrrevSME.integral_eq, he]⟩
