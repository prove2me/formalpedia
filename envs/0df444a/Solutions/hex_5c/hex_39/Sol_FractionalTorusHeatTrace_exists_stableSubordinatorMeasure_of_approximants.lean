-- Prove2me | solution 1 for FractionalTorusHeatTrace.exists_stableSubordinatorMeasure_of_approximants
-- status  : ACCEPTED   (prove)
-- author  : @Shiv__0
-- created : 2026-12-02T15:10:50.597516+00:00
-- url     : https://prove2.me/submissions/6b859565-aa44-44b6-bb5a-c2fd7cfa4fa9

import Definitions.hex_af.hex_2d.Def_FractionalTorusHeatTrace_Lattice
import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

set_option autoImplicit false

open MeasureTheory Filter Topology

namespace FractionalTorusHeatTrace

/-- Bounded continuous truncation `u ↦ exp (-λ max u 0)` for `λ ≥ 0`. -/
private noncomputable def laplaceBCF (lam : ℝ) (hlam : 0 ≤ lam) :
    BoundedContinuousFunction ℝ ℝ :=
  BoundedContinuousFunction.mkOfBound
    ⟨fun u => Real.exp (-lam * max u 0),
      Real.continuous_exp.comp (continuous_const.mul (continuous_id.max continuous_const))⟩
    1 (fun x y => by
      have hx0 : 0 < Real.exp (-lam * max x 0) := Real.exp_pos _
      have hy0 : 0 < Real.exp (-lam * max y 0) := Real.exp_pos _
      have hx1 : Real.exp (-lam * max x 0) ≤ 1 :=
        Real.exp_le_one_iff.mpr (by nlinarith [le_max_right x 0])
      have hy1 : Real.exp (-lam * max y 0) ≤ 1 :=
        Real.exp_le_one_iff.mpr (by nlinarith [le_max_right y 0])
      change |Real.exp (-lam * max x 0) - Real.exp (-lam * max y 0)| ≤ 1
      rw [abs_sub_le_iff]; constructor <;> linarith)

/-- Bounded continuous ramp supported on `(-∞, 0)` converging upward to `1_{(-∞, 0)}`. -/
private noncomputable def negRampBCF (m : ℕ) : BoundedContinuousFunction ℝ ℝ :=
  BoundedContinuousFunction.mkOfBound
    ⟨fun u => max 0 (min 1 (-((m : ℝ) + 1) * u)),
      continuous_const.max (continuous_const.min (continuous_const.mul continuous_id))⟩
    1 (fun x y => by
      have hx0 : 0 ≤ max 0 (min 1 (-((m : ℝ) + 1) * x)) := le_max_left _ _
      have hy0 : 0 ≤ max 0 (min 1 (-((m : ℝ) + 1) * y)) := le_max_left _ _
      have hx1 : max 0 (min 1 (-((m : ℝ) + 1) * x)) ≤ 1 := max_le zero_le_one (min_le_left _ _)
      have hy1 : max 0 (min 1 (-((m : ℝ) + 1) * y)) ≤ 1 := max_le zero_le_one (min_le_left _ _)
      change |max 0 (min 1 (-((m : ℝ) + 1) * x)) - max 0 (min 1 (-((m : ℝ) + 1) * y))| ≤ 1
      rw [abs_sub_le_iff]; constructor <;> linarith)

theorem exists_stableSubordinatorMeasure_of_approximants_proof
    (α : ℝ) (hα0 : 0 < α) (hα2 : α < 2)
    (μ : ℕ → Measure ℝ)
    (hprob : ∀ n, IsProbabilityMeasure (μ n))
    (hsupp : ∀ n, μ n (Set.Iio 0) = 0)
    (hlb : ∀ n (lam : ℝ), 0 ≤ lam →
      Real.exp (-lam ^ (α / 2)) ≤ ∫ u : ℝ, Real.exp (-lam * u) ∂(μ n))
    (htend : ∀ lam : ℝ, 0 ≤ lam →
      Filter.Tendsto (fun n => ∫ u : ℝ, Real.exp (-lam * u) ∂(μ n))
        Filter.atTop (nhds (Real.exp (-lam ^ (α / 2))))) :
    ∃ ν : Measure ℝ, IsStableSubordinatorMeasure α ν := by
  let P : ℕ → ProbabilityMeasure ℝ := fun n => ⟨μ n, hprob n⟩
  -- 1. Uniform tightness via Markov's inequality on `1 - exp (-u / R)`
  have htight : IsTightMeasureSet (((fun Q : ProbabilityMeasure ℝ => (Q : Measure ℝ)) '' Set.range P)) := by
    rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le]
    intro ε hε
    obtain ⟨δ, hδpos, hδle⟩ : ∃ δ : ℝ, 0 < δ ∧ ENNReal.ofReal δ ≤ ε := by
      rcases eq_or_ne ε ⊤ with rfl | htop
      · exact ⟨1, zero_lt_one, le_top⟩
      · exact ⟨ε.toReal, ENNReal.toReal_pos hε.ne' htop, by rw [ENNReal.ofReal_toReal htop]⟩
    have hcpos : 0 < 1 - Real.exp (-1) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by norm_num))
    have hlim0 : Tendsto (fun R : ℝ => (1 - Real.exp (-(R⁻¹) ^ (α / 2))) / (1 - Real.exp (-1)))
        atTop (nhds 0) := by
      have h1 : Tendsto (fun R : ℝ => (R⁻¹) ^ (α / 2)) atTop (nhds 0) := by
        have h0 : (0 : ℝ) ^ (α / 2) = 0 := Real.zero_rpow (half_pos hα0).ne'
        simpa [Function.comp_def, h0] using
          (Real.continuousAt_rpow_const 0 (α / 2) (Or.inr (half_pos hα0).le)).tendsto.comp
            tendsto_inv_atTop_zero
      have h2 : Tendsto (fun R : ℝ => 1 - Real.exp (-(R⁻¹) ^ (α / 2))) atTop (nhds 0) := by
        simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub
          ((Real.continuous_exp.comp continuous_neg).continuousAt.tendsto.comp h1)
      simpa using h2.div_const (1 - Real.exp (-1))
    obtain ⟨R, hRpos, hRbound⟩ : ∃ R : ℝ, 0 < R ∧
        (1 - Real.exp (-(R⁻¹) ^ (α / 2))) / (1 - Real.exp (-1)) ≤ δ := by
      have hev := (hlim0.eventually (Iio_mem_nhds hδpos)).and (eventually_gt_atTop (0 : ℝ))
      obtain ⟨R, hR1, hR2⟩ := hev.exists
      exact ⟨R, hR2, hR1.le⟩
    refine ⟨Set.Icc 0 R, isCompact_Icc, ?_⟩
    rintro _ ⟨_, ⟨n, rfl⟩, rfl⟩
    have := hprob n
    have hcompl : (Set.Icc (0 : ℝ) R)ᶜ = Set.Iio 0 ∪ Set.Ioi R := by
      ext u; simp only [Set.mem_compl_iff, Set.mem_Icc, Set.mem_union, Set.mem_Iio, Set.mem_Ioi,
        not_and_or, not_le]
    have htail : (μ n (Set.Ioi R)).toReal ≤ δ := by
      have hnonneg : ∀ᵐ u ∂(μ n), 0 ≤ u := by
        rw [ae_iff]; simpa [Set.Iio, not_le] using hsupp n
      have hint_exp : Integrable (fun u : ℝ => Real.exp (-R⁻¹ * u)) (μ n) := by
        refine Integrable.of_bound
          (Real.continuous_exp.comp (continuous_const.mul continuous_id)).aestronglyMeasurable 1 ?_
        filter_upwards [hnonneg] with u hu
        rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
        exact Real.exp_le_one_iff.mpr (by nlinarith [inv_pos.mpr hRpos])
      have hmarkov : (1 - Real.exp (-1)) * (μ n (Set.Ioi R)).toReal ≤
          ∫ u : ℝ, (1 - Real.exp (-R⁻¹ * u)) ∂(μ n) := by
        have h1 : (1 - Real.exp (-1)) * (μ n (Set.Ioi R)).toReal =
            ∫ u : ℝ, (Set.Ioi R).indicator (fun _ => 1 - Real.exp (-1)) u ∂(μ n) := by
          rw [integral_indicator measurableSet_Ioi, integral_const, smul_eq_mul, Measure.real,
            Measure.restrict_apply_univ, mul_comm]
        rw [h1]
        refine integral_mono_ae
          ((integrable_const _).indicator measurableSet_Ioi)
          ((integrable_const 1).sub hint_exp) ?_
        filter_upwards [hnonneg] with u hu
        by_cases huR : R < u
        · rw [Set.indicator_of_mem (Set.mem_Ioi.mpr huR)]
          have hdiv : -R⁻¹ * u ≤ -1 := by
            have : 1 ≤ R⁻¹ * u := by
              rw [inv_mul_eq_div, one_le_div hRpos]; exact huR.le
            linarith
          linarith [Real.exp_le_exp.mpr hdiv]
        · rw [Set.indicator_of_notMem (Set.mem_Ioi.not.mpr huR)]
          exact sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by nlinarith [inv_pos.mpr hRpos]))
      rw [integral_sub (integrable_const 1) hint_exp, integral_const, smul_eq_mul,
        Measure.real, measure_univ, ENNReal.toReal_one, one_mul] at hmarkov
      have hlbR := hlb n R⁻¹ (inv_pos.mpr hRpos).le
      have hstep : (1 - Real.exp (-1)) * (μ n (Set.Ioi R)).toReal ≤
          1 - Real.exp (-(R⁻¹) ^ (α / 2)) := by linarith
      exact ((le_div_iff₀' hcpos).mpr hstep).trans hRbound
    calc
      μ n (Set.Icc 0 R)ᶜ
          = μ n (Set.Iio 0 ∪ Set.Ioi R) := by rw [hcompl]
      _ ≤ μ n (Set.Iio 0) + μ n (Set.Ioi R) := measure_union_le _ _
      _ = μ n (Set.Ioi R) := by rw [hsupp n, zero_add]
      _ = ENNReal.ofReal (μ n (Set.Ioi R)).toReal :=
            (ENNReal.ofReal_toReal (measure_ne_top (μ n) _)).symm
      _ ≤ ENNReal.ofReal δ := ENNReal.ofReal_le_ofReal htail
      _ ≤ ε := hδle
  -- 2. Extract weak cluster point Q via Prokhorov compactness
  have hcomp : IsCompact (closure (Set.range P)) :=
    isCompact_closure_of_isTightMeasureSet htight
  have hle : Filter.map P atTop ≤ Filter.principal (closure (Set.range P)) :=
    Filter.tendsto_principal.mpr (Eventually.of_forall fun n => subset_closure ⟨n, rfl⟩)
  obtain ⟨Q, _, hcluster⟩ := hcomp.exists_clusterPt hle
  let ν : Measure ℝ := (Q : Measure ℝ)
  have : IsProbabilityMeasure ν := Q.prop
  -- Helper: cluster-point integral equals any convergent sequence limit
  have hcluster_int : ∀ (g : BoundedContinuousFunction ℝ ℝ) (L : ℝ),
      Tendsto (fun n => ∫ u : ℝ, g u ∂(μ n)) atTop (nhds L) →
      ∫ u : ℝ, g u ∂ν = L := by
    intro g L hL
    let Φ : ProbabilityMeasure ℝ → ℝ := fun R => ∫ u : ℝ, g u ∂(R : Measure ℝ)
    have hcont : Continuous Φ :=
      ProbabilityMeasure.continuous_integral_boundedContinuousFunction g
    have hcl : ClusterPt (Φ Q) (Filter.map (Φ ∘ P) atTop) := by
      rw [← Filter.map_map]
      exact hcluster.map hcont.continuousAt tendsto_map
    have hne : (nhds (Φ Q) ⊓ nhds L).NeBot := hcl.mono hL
    exact eq_of_nhds_neBot hne
  -- 3. Show ν((-∞, 0)) = 0 using continuous ramps
  have hν_Iio : ν (Set.Iio 0) = 0 := by
    have hramp0 : ∀ m : ℕ, ∫ u : ℝ, negRampBCF m u ∂ν = 0 := by
      intro m
      refine hcluster_int (negRampBCF m) 0 ?_
      have hzero : ∀ n, ∫ u : ℝ, negRampBCF m u ∂(μ n) = 0 := by
        intro n
        refine integral_eq_zero_of_ae ?_
        have hnonneg : ∀ᵐ u ∂(μ n), 0 ≤ u := by
          rw [ae_iff]; simpa [Set.Iio, not_le] using hsupp n
        filter_upwards [hnonneg] with u hu
        change max 0 (min 1 (-((m : ℝ) + 1) * u)) = 0
        have hle0 : -((m : ℝ) + 1) * u ≤ 0 := by nlinarith [Nat.cast_nonneg (α := ℝ) m]
        rw [min_eq_right (hle0.trans zero_le_one), max_eq_left hle0]
      simp [hzero]
    have htend_ramp : Tendsto (fun m => ∫ u : ℝ, negRampBCF m u ∂ν) atTop
        (nhds (ν (Set.Iio 0)).toReal) := by
      have hlim : ∫ u : ℝ, (Set.Iio 0).indicator (fun _ => (1 : ℝ)) u ∂ν =
          (ν (Set.Iio 0)).toReal := by
        rw [integral_indicator measurableSet_Iio, integral_const, smul_eq_mul, mul_one,
          Measure.real, Measure.restrict_apply_univ]
      rw [← hlim]
      refine tendsto_integral_of_dominated_convergence (fun _ => (1 : ℝ))
        (fun m => (negRampBCF m).continuous.aestronglyMeasurable)
        (integrable_const 1)
        (fun m => ae_of_all _ fun u => by
          change ‖max 0 (min 1 (-((m : ℝ) + 1) * u))‖ ≤ 1
          rw [Real.norm_eq_abs, abs_of_nonneg (le_max_left _ _)]
          exact max_le zero_le_one (min_le_left _ _))
        (ae_of_all _ fun u => ?_)
      by_cases hu : u < 0
      · obtain ⟨N, hN⟩ := exists_nat_gt (-u)⁻¹
        refine tendsto_atTop_of_eventually_const (i₀ := N) fun m hm => ?_
        rw [Set.indicator_of_mem (Set.mem_Iio.mpr hu)]
        change max 0 (min 1 (-((m : ℝ) + 1) * u)) = 1
        have hpos : 0 < -u := neg_pos.mpr hu
        have hge1 : 1 ≤ -((m : ℝ) + 1) * u := by
          have h1 : (-u)⁻¹ < (m : ℝ) + 1 := by
            have : (N : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr hm
            linarith
          have h2 : 1 < ((m : ℝ) + 1) * (-u) := (inv_lt_iff_one_lt_mul₀ hpos).mp h1
          linarith
        rw [min_eq_left hge1, max_eq_right zero_le_one]
      · push Not at hu
        refine tendsto_atTop_of_eventually_const (i₀ := 0) fun m _ => ?_
        rw [Set.indicator_of_notMem (Set.mem_Iio.not.mpr (not_lt.mpr hu))]
        change max 0 (min 1 (-((m : ℝ) + 1) * u)) = 0
        have hle0 : -((m : ℝ) + 1) * u ≤ 0 := by nlinarith [Nat.cast_nonneg (α := ℝ) m]
        rw [min_eq_right (hle0.trans zero_le_one), max_eq_left hle0]
    have htoReal : (ν (Set.Iio 0)).toReal = 0 :=
      tendsto_nhds_unique htend_ramp (by simp [hramp0])
    exact (ENNReal.toReal_eq_zero_iff (ν (Set.Iio 0))).mp htoReal |>.resolve_right
      (measure_ne_top ν _)
  -- 4. Laplace transform identity for ν
  have hν_lap : ∀ lam : ℝ, 0 ≤ lam →
      ∫ u : ℝ, Real.exp (-lam * u) ∂ν = Real.exp (-lam ^ (α / 2)) := by
    intro lam hlam
    have hcongr_ν : ∫ u : ℝ, Real.exp (-lam * u) ∂ν = ∫ u : ℝ, laplaceBCF lam hlam u ∂ν := by
      refine integral_congr_ae ?_
      have hnonneg : ∀ᵐ u ∂ν, 0 ≤ u := by
        rw [ae_iff]; simpa [Set.Iio, not_le] using hν_Iio
      filter_upwards [hnonneg] with u hu
      simp [laplaceBCF, max_eq_left hu]
    rw [hcongr_ν]
    refine hcluster_int (laplaceBCF lam hlam) (Real.exp (-lam ^ (α / 2))) ?_
    have heq : (fun n => ∫ u : ℝ, laplaceBCF lam hlam u ∂(μ n)) =
        (fun n => ∫ u : ℝ, Real.exp (-lam * u) ∂(μ n)) := by
      funext n
      refine integral_congr_ae ?_
      have hnonneg : ∀ᵐ u ∂(μ n), 0 ≤ u := by
        rw [ae_iff]; simpa [Set.Iio, not_le] using hsupp n
      filter_upwards [hnonneg] with u hu
      simp [laplaceBCF, max_eq_left hu]
    rw [heq]
    exact htend lam hlam
  -- 5. Eliminate mass at {0} via Dominated Convergence as λ = m → ∞
  have hν_zero : ν ({0} : Set ℝ) = 0 := by
    have htend_zero : Tendsto (fun m : ℕ => ∫ u : ℝ, Real.exp (-(m : ℝ) * u) ∂ν) atTop
        (nhds (ν ({0} : Set ℝ)).toReal) := by
      have hlim : ∫ u : ℝ, ({0} : Set ℝ).indicator (fun _ => (1 : ℝ)) u ∂ν =
          (ν ({0} : Set ℝ)).toReal := by
        rw [integral_indicator (measurableSet_singleton 0), integral_const, smul_eq_mul, mul_one,
          Measure.real, Measure.restrict_apply_univ]
      rw [← hlim]
      have hnonneg : ∀ᵐ u ∂ν, 0 ≤ u := by
        rw [ae_iff]; simpa [Set.Iio, not_le] using hν_Iio
      refine tendsto_integral_of_dominated_convergence (fun _ => (1 : ℝ))
        (fun m => (Real.continuous_exp.comp (continuous_const.mul continuous_id)).aestronglyMeasurable)
        (integrable_const 1)
        (fun m => by
          filter_upwards [hnonneg] with u hu
          rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
          exact Real.exp_le_one_iff.mpr (by nlinarith [Nat.cast_nonneg (α := ℝ) m])) ?_
      filter_upwards [hnonneg] with u hu
      rcases hu.eq_or_lt with rfl | hupos
      · simp
      · rw [Set.indicator_of_notMem (Set.mem_singleton_iff.not.mpr hupos.ne')]
        have h1 : Tendsto (fun m : ℕ => -(m : ℝ) * u) atTop atBot := by
          have hmul : Tendsto (fun m : ℕ => (m : ℝ) * u) atTop atTop :=
            tendsto_natCast_atTop_atTop.atTop_mul_const hupos
          exact (Filter.tendsto_neg_atTop_atBot.comp hmul).congr (fun m => (neg_mul (m : ℝ) u).symm)
        exact Real.tendsto_exp_atBot.comp h1
    have htend_rhs : Tendsto (fun m : ℕ => ∫ u : ℝ, Real.exp (-(m : ℝ) * u) ∂ν) atTop (nhds 0) := by
      simp_rw [fun m : ℕ => hν_lap (m : ℝ) (Nat.cast_nonneg m)]
      have hpow : Tendsto (fun m : ℕ => (m : ℝ) ^ (α / 2)) atTop atTop :=
        (tendsto_rpow_atTop (half_pos hα0)).comp tendsto_natCast_atTop_atTop
      exact Real.tendsto_exp_atBot.comp (Filter.tendsto_neg_atTop_atBot.comp hpow)
    have htoReal : (ν ({0} : Set ℝ)).toReal = 0 :=
      tendsto_nhds_unique htend_zero htend_rhs
    exact (ENNReal.toReal_eq_zero_iff (ν ({0} : Set ℝ))).mp htoReal |>.resolve_right
      (measure_ne_top ν _)
  have hν_Iic : ν (Set.Iic 0) = 0 := by
    have hunion : Set.Iic (0 : ℝ) = Set.Iio 0 ∪ {0} := by
      ext u; simp [le_iff_lt_or_eq]
    rw [hunion]
    exact le_antisymm ((measure_union_le _ _).trans (by simp [hν_Iio, hν_zero])) bot_le
  exact ⟨ν, ⟨Q.prop, hν_Iic, hν_lap⟩⟩

end FractionalTorusHeatTrace

theorem solution
    (α : ℝ) (hα0 : 0 < α) (hα2 : α < 2)
    (μ : ℕ → Measure ℝ)
    (hprob : ∀ n, IsProbabilityMeasure (μ n))
    (hsupp : ∀ n, μ n (Set.Iio 0) = 0)
    (hlb : ∀ n (lam : ℝ), 0 ≤ lam →
      Real.exp (-lam ^ (α / 2)) ≤ ∫ u : ℝ, Real.exp (-lam * u) ∂(μ n))
    (htend : ∀ lam : ℝ, 0 ≤ lam →
      Filter.Tendsto (fun n => ∫ u : ℝ, Real.exp (-lam * u) ∂(μ n))
        Filter.atTop (nhds (Real.exp (-lam ^ (α / 2))))) :
    ∃ ν : Measure ℝ, FractionalTorusHeatTrace.IsStableSubordinatorMeasure α ν := by
  exact FractionalTorusHeatTrace.exists_stableSubordinatorMeasure_of_approximants_proof
    α hα0 hα2 μ hprob hsupp hlb htend
