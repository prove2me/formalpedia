-- Prove2me | solution 1 for QMaxCutSDP.Rounding.lemma_5
-- status  : ACCEPTED   (prove)
-- author  : @OvermanOu
-- created : 2026-12-10T03:39:01.008538+00:00
-- url     : https://prove2.me/submissions/539c903f-2b19-47cd-b906-fa10df39377a

import Mathlib
import Definitions.hex_8c.hex_0f.Def_QMaxCutSDP_Rounding_Model
import Theorems.hex_42.hex_75.Thm_QMaxCutSDP_Rounding_eq_19

open Matrix MeasureTheory ProbabilityTheory

namespace QMaxCutSDPPortLem5

open QMaxCutSDP.Rounding

private instance stdGaussian_isProbabilityMeasure (N : ℕ) :
    IsProbabilityMeasure (QMaxCutSDP.Rounding.stdGaussian N) := by
  unfold QMaxCutSDP.Rounding.stdGaussian
  infer_instance

private lemma dotProduct_continuous {N : ℕ} (u : SDPVector N) :
    Continuous (fun r : SDPVector N => u ⬝ᵥ r) := by
  unfold dotProduct
  exact continuous_finsetSum _ fun k _ => continuous_const.mul (continuous_apply k)

private lemma map_dotProduct_stdGaussian {N : ℕ} {u : SDPVector N} (hu : u ⬝ᵥ u = 1) :
    (QMaxCutSDP.Rounding.stdGaussian N).map (fun r => u ⬝ᵥ r) = gaussianReal 0 1 := by
  have hmeas : Measurable (fun r : SDPVector N => u ⬝ᵥ r) := (dotProduct_continuous u).measurable
  have : IsProbabilityMeasure ((QMaxCutSDP.Rounding.stdGaussian N).map (fun r => u ⬝ᵥ r)) :=
    Measure.isProbabilityMeasure_map hmeas.aemeasurable
  refine Measure.ext_of_charFun (funext fun t => ?_)
  rw [charFun_apply_real, integral_map hmeas.aemeasurable
    (by fun_prop : Continuous fun x : ℝ => Complex.exp (↑t * ↑x * Complex.I)).aestronglyMeasurable]
  have hexp : ∀ r : SDPVector N,
      Complex.exp ((t : ℂ) * ((u ⬝ᵥ r : ℝ) : ℂ) * Complex.I) =
        ∏ k : Fin N, Complex.exp (((t * u k : ℝ) : ℂ) * (r k : ℂ) * Complex.I) := by
    intro r
    rw [← Complex.exp_sum]
    congr 1
    simp only [dotProduct, Complex.ofReal_sum, Complex.ofReal_mul, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ => by ring
  simp_rw [hexp]
  unfold QMaxCutSDP.Rounding.stdGaussian
  rw [MeasureTheory.integral_fintype_prod_eq_prod
    (f := fun (k : Fin N) (x : ℝ) => Complex.exp (((t * u k : ℝ) : ℂ) * (x : ℂ) * Complex.I))]
  have hterm : ∀ k : Fin N,
      ∫ x : ℝ, Complex.exp (((t * u k : ℝ) : ℂ) * (x : ℂ) * Complex.I) ∂gaussianReal 0 1 =
        Complex.exp (-((t * u k : ℝ) : ℂ) ^ 2 / 2) := by
    intro k
    rw [← charFun_apply_real, charFun_gaussianReal]
    congr 1; push_cast; ring
  simp_rw [hterm]
  rw [← Complex.exp_sum, charFun_gaussianReal]
  simp only [Complex.ofReal_zero, mul_zero, zero_mul, NNReal.coe_one, Complex.ofReal_one, one_mul,
    zero_sub]
  congr 1
  have hsum : ∑ k : Fin N, -((t * u k : ℝ) : ℂ) ^ 2 / 2 =
      -((t : ℂ) ^ 2) * ((u ⬝ᵥ u : ℝ) : ℂ) / 2 := by
    simp only [dotProduct, Complex.ofReal_sum, Complex.ofReal_mul, Finset.mul_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun k _ => by ring
  rw [hsum, hu, Complex.ofReal_one, mul_one]; ring

private lemma map_pair_stdGaussian {N : ℕ} {u u' : SDPVector N}
    (hu : u ⬝ᵥ u = 1) (hu' : u' ⬝ᵥ u' = 1) (hortho : u ⬝ᵥ u' = 0) :
    (QMaxCutSDP.Rounding.stdGaussian N).map (fun r => (u ⬝ᵥ r, u' ⬝ᵥ r)) =
      (gaussianReal 0 1).prod (gaussianReal 0 1) := by
  let T : SDPVector N → ℝ × ℝ := fun r => (u ⬝ᵥ r, u' ⬝ᵥ r)
  have hT_cont : Continuous T := (dotProduct_continuous u).prodMk (dotProduct_continuous u')
  have : IsProbabilityMeasure ((QMaxCutSDP.Rounding.stdGaussian N).map T) :=
    Measure.isProbabilityMeasure_map hT_cont.measurable.aemeasurable
  refine Measure.ext_of_charFunDual (funext fun L => ?_)
  set a : ℝ := L (1, 0)
  set b : ℝ := L (0, 1)
  have hL : ∀ p : ℝ × ℝ, L p = a * p.1 + b * p.2 := fun p => by
    have hp : p = p.1 • ((1 : ℝ), (0 : ℝ)) + p.2 • ((0 : ℝ), (1 : ℝ)) := by
      ext <;> simp
    conv_lhs => rw [hp]
    rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    ring
  rw [charFunDual_apply, charFunDual_apply,
    integral_map hT_cont.measurable.aemeasurable
      (by fun_prop : Continuous fun p : ℝ × ℝ => Complex.exp ((L p : ℂ) * Complex.I)).aestronglyMeasurable]
  have hlhs : ∫ r : SDPVector N, Complex.exp ((L (T r) : ℂ) * Complex.I)
        ∂QMaxCutSDP.Rounding.stdGaussian N =
      Complex.exp (-((a : ℂ) ^ 2 + (b : ℂ) ^ 2) / 2) := by
    have hexp : ∀ r : SDPVector N,
        Complex.exp ((L (T r) : ℂ) * Complex.I) =
          ∏ k : Fin N, Complex.exp (((a * u k + b * u' k : ℝ) : ℂ) * (r k : ℂ) * Complex.I) := by
      intro r
      rw [← Complex.exp_sum, hL (T r)]
      congr 1
      simp only [T, dotProduct, Complex.ofReal_add, Complex.ofReal_sum, Complex.ofReal_mul,
        Finset.mul_sum]
      rw [← Finset.sum_add_distrib, Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ => by ring
    simp_rw [hexp]
    unfold QMaxCutSDP.Rounding.stdGaussian
    rw [MeasureTheory.integral_fintype_prod_eq_prod
      (f := fun (k : Fin N) (x : ℝ) => Complex.exp (((a * u k + b * u' k : ℝ) : ℂ) * (x : ℂ) * Complex.I))]
    have hterm : ∀ k : Fin N,
        ∫ x : ℝ, Complex.exp (((a * u k + b * u' k : ℝ) : ℂ) * (x : ℂ) * Complex.I)
            ∂gaussianReal 0 1 =
          Complex.exp (-((a * u k + b * u' k : ℝ) : ℂ) ^ 2 / 2) := by
      intro k
      rw [← charFun_apply_real, charFun_gaussianReal]
      congr 1; push_cast; ring
    simp_rw [hterm]
    rw [← Complex.exp_sum]
    congr 1
    have hsum : ∑ k : Fin N, -((a * u k + b * u' k : ℝ) : ℂ) ^ 2 / 2 =
        -(((a : ℂ) ^ 2 * ((u ⬝ᵥ u : ℝ) : ℂ) +
           2 * (a : ℂ) * (b : ℂ) * ((u ⬝ᵥ u' : ℝ) : ℂ) +
           (b : ℂ) ^ 2 * ((u' ⬝ᵥ u' : ℝ) : ℂ)) / 2) := by
      simp only [dotProduct, Complex.ofReal_sum, Complex.ofReal_mul, Finset.mul_sum, Finset.sum_div,
        ← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun k _ => by push_cast; ring
    rw [hsum, hu, hu', hortho]
    push_cast
    ring
  have hrhs : ∫ p : ℝ × ℝ, Complex.exp ((L p : ℂ) * Complex.I)
        ∂(gaussianReal 0 1).prod (gaussianReal 0 1) =
      Complex.exp (-((a : ℂ) ^ 2 + (b : ℂ) ^ 2) / 2) := by
    have hint : Integrable (fun p : ℝ × ℝ => Complex.exp ((L p : ℂ) * Complex.I))
        ((gaussianReal 0 1).prod (gaussianReal 0 1)) := by
      refine Integrable.of_bound
        (by fun_prop : Continuous fun p : ℝ × ℝ => Complex.exp ((L p : ℂ) * Complex.I)).aestronglyMeasurable
        1 (Filter.Eventually.of_forall fun p => ?_)
      rw [Complex.norm_exp_ofReal_mul_I]
    rw [MeasureTheory.integral_prod _ hint]
    have hsep : ∀ x y : ℝ,
        Complex.exp ((L (x, y) : ℂ) * Complex.I) =
          Complex.exp ((a : ℂ) * (x : ℂ) * Complex.I) *
            Complex.exp ((b : ℂ) * (y : ℂ) * Complex.I) := by
      intro x y
      rw [hL (x, y), ← Complex.exp_add]
      congr 1; push_cast; ring
    simp_rw [hsep, integral_const_mul, integral_mul_const]
    rw [← charFun_apply_real, ← charFun_apply_real, charFun_gaussianReal, charFun_gaussianReal,
      ← Complex.exp_add]
    congr 1
    simp; ring
  rw [hlhs, hrhs]

private lemma gaussian_radial_integral :
    ∫ r in Set.Ioi (0 : ℝ), r * Real.exp (-(r ^ 2 / 2)) = 1 := by
  have hderiv : ∀ r ∈ Set.Ici (0 : ℝ),
      HasDerivAt (fun x : ℝ => -Real.exp (-(x ^ 2 / 2))) (r * Real.exp (-(r ^ 2 / 2))) r := by
    intro r _
    have h1 : HasDerivAt (fun x : ℝ => -(x ^ 2 / 2)) (-r) r := by
      have h := (((hasDerivAt_pow 2 r).div_const 2).neg)
      exact h.congr_deriv (by norm_num)
    have h2 := (Real.hasDerivAt_exp _).comp r h1
    exact h2.neg.congr_deriv (by ring)
  have htendInf : Filter.Tendsto (fun x : ℝ => -Real.exp (-(x ^ 2 / 2)))
      Filter.atTop (nhds 0) := by
    have hsq : Filter.Tendsto (fun x : ℝ => -(x ^ 2 / 2)) Filter.atTop Filter.atBot := by
      have h1 : Filter.Tendsto (fun x : ℝ => x ^ 2) Filter.atTop Filter.atTop :=
        Filter.tendsto_pow_atTop (by norm_num)
      have h2 : Filter.Tendsto (fun x : ℝ => x ^ 2 / 2) Filter.atTop Filter.atTop :=
        h1.atTop_div_const (by norm_num)
      exact Filter.tendsto_neg_atTop_atBot.comp h2
    simpa using (Real.tendsto_exp_atBot.comp hsq).neg
  have hnn : ∀ r ∈ Set.Ioi (0 : ℝ), 0 ≤ r * Real.exp (-(r ^ 2 / 2)) :=
    fun r hr => mul_nonneg (le_of_lt hr) (Real.exp_pos _).le
  have hint := MeasureTheory.integral_Ioi_of_hasDerivAt_of_nonneg' hderiv hnn htendInf
  simpa using hint

private lemma angular_cut_measure {θ : ℝ} (h0 : 0 ≤ θ) (hπ : θ ≤ Real.pi) :
    ∫ φ in Set.Ioc (-Real.pi) Real.pi,
      Set.indicator {t : ℝ | (0 < Real.cos t) ≠ (0 < Real.cos (t - θ))} (fun _ => (1 : ℝ)) φ =
      2 * θ := by
  set A : Set ℝ := {t : ℝ | (0 < Real.cos t) ≠ (0 < Real.cos (t - θ))}
  set g : ℝ → ℝ := A.indicator (fun _ => (1 : ℝ))
  have hg_per : Function.Periodic g (2 * Real.pi) := by
    intro t
    have hmem : t + 2 * Real.pi ∈ A ↔ t ∈ A := by
      simp only [A, Set.mem_ofPred_eq, Real.cos_add_two_pi,
        show t + 2 * Real.pi - θ = (t - θ) + 2 * Real.pi by ring]
    by_cases ht : t ∈ A
    · rw [show g (t + 2 * Real.pi) = 1 from Set.indicator_of_mem (hmem.mpr ht) _,
        show g t = 1 from Set.indicator_of_mem ht _]
    · rw [show g (t + 2 * Real.pi) = 0 from Set.indicator_of_notMem (mt hmem.mp ht) _,
        show g t = 0 from Set.indicator_of_notMem ht _]
  have hshift : ∫ φ in Set.Ioc (-Real.pi) Real.pi, g φ =
      ∫ φ in Set.Ioc (-(Real.pi / 2)) (3 * Real.pi / 2), g φ := by
    rw [← intervalIntegral.integral_of_le (by linarith [Real.pi_pos]),
        ← intervalIntegral.integral_of_le (by linarith [Real.pi_pos])]
    have h1 := hg_per.intervalIntegral_add_eq (-Real.pi) (-(Real.pi / 2))
    rw [show -Real.pi + 2 * Real.pi = Real.pi by ring,
        show -(Real.pi / 2) + 2 * Real.pi = 3 * Real.pi / 2 by ring] at h1
    exact h1
  rw [hshift]
  have hA_meas : MeasurableSet A := by
    have h1 : MeasurableSet {t : ℝ | 0 < Real.cos t} :=
      (isOpen_lt continuous_const Real.continuous_cos).measurableSet
    have h2 : MeasurableSet {t : ℝ | 0 < Real.cos (t - θ)} :=
      (isOpen_lt continuous_const (Real.continuous_cos.comp (continuous_id.sub continuous_const))).measurableSet
    have hEq : A = ({t : ℝ | 0 < Real.cos t} \ {t : ℝ | 0 < Real.cos (t - θ)}) ∪
        ({t : ℝ | 0 < Real.cos (t - θ)} \ {t : ℝ | 0 < Real.cos t}) := by
      ext t; simp only [A, Set.mem_ofPred_eq, Set.mem_union, Set.mem_sdiff, ne_eq, eq_iff_iff]; tauto
    rw [hEq]
    exact (h1.diff h2).union (h2.diff h1)
  rw [MeasureTheory.integral_indicator_const _ hA_meas, smul_eq_mul, mul_one,
      Measure.real, Measure.restrict_apply hA_meas]
  have hsub_lo :
      Set.Ioo (-(Real.pi / 2)) (θ - Real.pi / 2) ∪ Set.Ioo (Real.pi / 2) (θ + Real.pi / 2) ⊆
        A ∩ Set.Ioc (-(Real.pi / 2)) (3 * Real.pi / 2) := by
    intro t ht
    rcases ht with ⟨ht1, ht2⟩ | ⟨ht1, ht2⟩
    · refine ⟨?_, ht1, by linarith⟩
      have hc1 : 0 < Real.cos t := Real.cos_pos_of_mem_Ioo ⟨ht1, by linarith⟩
      have hc2 : Real.cos (t - θ) < 0 := by
        have hneg : 0 < Real.cos (t - θ + Real.pi) :=
          Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
        rw [Real.cos_add_pi] at hneg
        linarith
      simp only [A, Set.mem_ofPred_eq, ne_eq, eq_iff_iff]
      intro hiff; exact not_lt.mpr hc2.le (hiff.mp hc1)
    · refine ⟨?_, by linarith, by linarith⟩
      have hc1 : Real.cos t < 0 := by
        have hneg : 0 < Real.cos (t - Real.pi) :=
          Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
        rw [Real.cos_sub_pi] at hneg
        linarith
      have hc2 : 0 < Real.cos (t - θ) := Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
      simp only [A, Set.mem_ofPred_eq, ne_eq, eq_iff_iff]
      intro hiff; exact not_lt.mpr hc1.le (hiff.mpr hc2)
  have hsub_hi :
      A ∩ Set.Ioc (-(Real.pi / 2)) (3 * Real.pi / 2) ⊆
        (Set.Icc (-(Real.pi / 2)) (θ - Real.pi / 2) ∪ Set.Icc (Real.pi / 2) (θ + Real.pi / 2)) ∪
          {3 * Real.pi / 2} := by
    intro t ⟨htA, htlo, hthi⟩
    by_cases htop : t = 3 * Real.pi / 2
    · exact Or.inr htop
    · refine Or.inl ?_
      have hthi' : t < 3 * Real.pi / 2 := lt_of_le_of_ne hthi htop
      by_contra hnot
      simp only [Set.mem_union, Set.mem_Icc, not_or, not_and, not_le] at hnot
      rcases lt_or_ge t (Real.pi / 2) with ht_mid | ht_mid
      · have hgt : θ - Real.pi / 2 < t := hnot.1 htlo.le
        have hc1 : 0 < Real.cos t := Real.cos_pos_of_mem_Ioo ⟨htlo, ht_mid⟩
        have hc2 : 0 < Real.cos (t - θ) := Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
        exact htA (propext ⟨fun _ => hc2, fun _ => hc1⟩)
      · have hgt : θ + Real.pi / 2 < t := hnot.2 ht_mid
        have hc1 : Real.cos t ≤ 0 :=
          Real.cos_nonpos_of_pi_div_two_le_of_le ht_mid (by linarith)
        have hc2 : Real.cos (t - θ) ≤ 0 :=
          Real.cos_nonpos_of_pi_div_two_le_of_le (by linarith) (by linarith)
        exact htA (propext ⟨fun h => absurd h (not_lt.mpr hc1), fun h => absurd h (not_lt.mpr hc2)⟩)
  have hdisj : Disjoint (Set.Ioo (-(Real.pi / 2)) (θ - Real.pi / 2))
      (Set.Ioo (Real.pi / 2) (θ + Real.pi / 2)) := by
    rw [Set.disjoint_left]; intro t ht1 ht2; linarith [ht1.2, ht2.1]
  have hvol_lo : ENNReal.ofReal (2 * θ) ≤ volume (A ∩ Set.Ioc (-(Real.pi / 2)) (3 * Real.pi / 2)) := by
    calc ENNReal.ofReal (2 * θ)
        = ENNReal.ofReal θ + ENNReal.ofReal θ := by rw [← ENNReal.ofReal_add h0 h0]; ring_nf
      _ = volume (Set.Ioo (-(Real.pi / 2)) (θ - Real.pi / 2)) +
            volume (Set.Ioo (Real.pi / 2) (θ + Real.pi / 2)) := by
          rw [Real.volume_Ioo, Real.volume_Ioo]; congr 2 <;> ring
      _ = volume (Set.Ioo (-(Real.pi / 2)) (θ - Real.pi / 2) ∪
            Set.Ioo (Real.pi / 2) (θ + Real.pi / 2)) := by
          rw [measure_union hdisj measurableSet_Ioo]
      _ ≤ volume (A ∩ Set.Ioc (-(Real.pi / 2)) (3 * Real.pi / 2)) := measure_mono hsub_lo
  have hvol_hi : volume (A ∩ Set.Ioc (-(Real.pi / 2)) (3 * Real.pi / 2)) ≤ ENNReal.ofReal (2 * θ) := by
    calc volume (A ∩ Set.Ioc (-(Real.pi / 2)) (3 * Real.pi / 2))
        ≤ volume ((Set.Icc (-(Real.pi / 2)) (θ - Real.pi / 2) ∪
            Set.Icc (Real.pi / 2) (θ + Real.pi / 2)) ∪ {3 * Real.pi / 2}) := measure_mono hsub_hi
      _ ≤ volume (Set.Icc (-(Real.pi / 2)) (θ - Real.pi / 2) ∪
            Set.Icc (Real.pi / 2) (θ + Real.pi / 2)) + volume ({3 * Real.pi / 2} : Set ℝ) :=
          measure_union_le _ _
      _ = volume (Set.Icc (-(Real.pi / 2)) (θ - Real.pi / 2) ∪
            Set.Icc (Real.pi / 2) (θ + Real.pi / 2)) := by simp
      _ ≤ volume (Set.Icc (-(Real.pi / 2)) (θ - Real.pi / 2)) +
            volume (Set.Icc (Real.pi / 2) (θ + Real.pi / 2)) := measure_union_le _ _
      _ = ENNReal.ofReal θ + ENNReal.ofReal θ := by
          rw [Real.volume_Icc, Real.volume_Icc]; congr 2 <;> ring
      _ = ENNReal.ofReal (2 * θ) := by rw [← ENNReal.ofReal_add h0 h0]; ring_nf
  have hvol : volume (A ∩ Set.Ioc (-(Real.pi / 2)) (3 * Real.pi / 2)) = ENNReal.ofReal (2 * θ) :=
    le_antisymm hvol_hi hvol_lo
  rw [hvol, ENNReal.toReal_ofReal (by linarith)]

private lemma gaussian_2d_cut_prob {θ : ℝ} (h0 : 0 ≤ θ) (hπ : θ ≤ Real.pi) :
    (((gaussianReal 0 1).prod (gaussianReal 0 1))
      {p : ℝ × ℝ | (0 < p.1) ≠ (0 < Real.cos θ * p.1 + Real.sin θ * p.2)}).toReal =
      θ / Real.pi := by
  set W : Set (ℝ × ℝ) := {p : ℝ × ℝ | (0 < p.1) ≠ (0 < Real.cos θ * p.1 + Real.sin θ * p.2)}
  have hW_meas : MeasurableSet W := by
    have h1 : MeasurableSet {p : ℝ × ℝ | 0 < p.1} :=
      (isOpen_lt continuous_const continuous_fst).measurableSet
    have h2 : MeasurableSet {p : ℝ × ℝ | 0 < Real.cos θ * p.1 + Real.sin θ * p.2} :=
      (isOpen_lt continuous_const
        ((continuous_const.mul continuous_fst).add (continuous_const.mul continuous_snd))).measurableSet
    have hEq : W = ({p : ℝ × ℝ | 0 < p.1} \ {p : ℝ × ℝ | 0 < Real.cos θ * p.1 + Real.sin θ * p.2}) ∪
        ({p : ℝ × ℝ | 0 < Real.cos θ * p.1 + Real.sin θ * p.2} \ {p : ℝ × ℝ | 0 < p.1}) := by
      ext p; simp only [W, Set.mem_ofPred_eq, Set.mem_union, Set.mem_sdiff, ne_eq, eq_iff_iff]; tauto
    rw [hEq]
    exact (h1.diff h2).union (h2.diff h1)
  have hmeas_eq : (((gaussianReal 0 1).prod (gaussianReal 0 1)) W).toReal =
      ∫ p : ℝ × ℝ, W.indicator (fun _ => (1 : ℝ)) p ∂((gaussianReal 0 1).prod (gaussianReal 0 1)) := by
    rw [MeasureTheory.integral_indicator_const _ hW_meas, smul_eq_mul, mul_one, Measure.real]
  rw [hmeas_eq]
  have hint_prod : Integrable (W.indicator (fun _ => (1 : ℝ)))
      ((gaussianReal 0 1).prod (gaussianReal 0 1)) :=
    (integrable_const (1 : ℝ)).indicator hW_meas
  rw [MeasureTheory.integral_prod _ hint_prod]
  have hpdf : ∀ x : ℝ, gaussianPDFReal 0 1 x = (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(x ^ 2 / 2)) := by
    intro x
    simp [gaussianPDFReal, sub_zero, div_eq_mul_inv]
  have hstep1 : ∀ x : ℝ,
      ∫ y : ℝ, W.indicator (fun _ => (1 : ℝ)) (x, y) ∂gaussianReal 0 1 =
        ∫ y : ℝ, W.indicator (fun _ => (1 : ℝ)) (x, y) * gaussianPDFReal 0 1 y := by
    intro x
    rw [gaussianReal_of_var_ne_zero 0 one_ne_zero, integral_withDensity_eq_integral_toReal_smul]
    · simp only [smul_eq_mul, mul_comm (W.indicator _ _), gaussianPDF_def]
      refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
      dsimp only
      rw [ENNReal.toReal_ofReal (gaussianPDFReal_nonneg 0 1 y)]
    · exact measurable_gaussianPDF 0 1
    · exact Filter.Eventually.of_forall fun _ => gaussianPDF_lt_top
  simp_rw [hstep1]
  rw [gaussianReal_of_var_ne_zero 0 one_ne_zero, integral_withDensity_eq_integral_toReal_smul
    (measurable_gaussianPDF 0 1) (Filter.Eventually.of_forall fun _ => gaussianPDF_lt_top)]
  have hstep2 :
      ∫ x : ℝ, (gaussianPDF 0 1 x).toReal •
          (∫ y : ℝ, W.indicator (fun _ => (1 : ℝ)) (x, y) * gaussianPDFReal 0 1 y) =
        ∫ x : ℝ, ∫ y : ℝ,
          W.indicator (fun q : ℝ × ℝ => (2 * Real.pi)⁻¹ * Real.exp (-((q.1 ^ 2 + q.2 ^ 2) / 2))) (x, y) := by
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    dsimp only
    rw [gaussianPDF_def, ENNReal.toReal_ofReal (gaussianPDFReal_nonneg 0 1 x), smul_eq_mul,
        ← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
    dsimp only
    by_cases hxy : (x, y) ∈ W
    · rw [Set.indicator_of_mem hxy, Set.indicator_of_mem hxy, one_mul, hpdf x, hpdf y]
      have hsq : (Real.sqrt (2 * Real.pi))⁻¹ * (Real.sqrt (2 * Real.pi))⁻¹ = (2 * Real.pi)⁻¹ := by
        rw [← mul_inv, Real.mul_self_sqrt (by positivity)]
      calc (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(x ^ 2 / 2)) *
              ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(y ^ 2 / 2)))
          = ((Real.sqrt (2 * Real.pi))⁻¹ * (Real.sqrt (2 * Real.pi))⁻¹) *
              (Real.exp (-(x ^ 2 / 2)) * Real.exp (-(y ^ 2 / 2))) := by ring
        _ = (2 * Real.pi)⁻¹ * Real.exp (-((x ^ 2 + y ^ 2) / 2)) := by
            rw [hsq, ← Real.exp_add]; congr 2; ring
    · simp [Set.indicator_of_notMem hxy]
  rw [hstep2]
  have hint_vol : Integrable
      (W.indicator (fun q : ℝ × ℝ => (2 * Real.pi)⁻¹ * Real.exp (-((q.1 ^ 2 + q.2 ^ 2) / 2))))
      (volume : Measure (ℝ × ℝ)) := by
    have hgauss : Integrable (fun q : ℝ × ℝ => (2 * Real.pi)⁻¹ * Real.exp (-((q.1 ^ 2 + q.2 ^ 2) / 2)))
        (volume.prod volume) := by
      have h1 : Integrable (fun x : ℝ => Real.exp (-(x ^ 2 / 2))) volume := by
        simpa [div_eq_mul_inv, mul_comm] using integrable_exp_neg_mul_sq (show (0 : ℝ) < 1 / 2 by norm_num)
      have h2 := h1.mul_prod h1
      have h3 := h2.const_mul (2 * Real.pi)⁻¹
      refine h3.congr (Filter.Eventually.of_forall fun q => ?_)
      dsimp only
      rw [← Real.exp_add]
      congr 2; ring
    exact hgauss.indicator hW_meas
  rw [← MeasureTheory.integral_prod _ hint_vol, ← Measure.volume_eq_prod, ← integral_comp_polarCoord_symm]
  set A : Set ℝ := {t : ℝ | (0 < Real.cos t) ≠ (0 < Real.cos (t - θ))}
  have hpolar :
      ∫ p in polarCoord.target,
          p.1 • W.indicator (fun q : ℝ × ℝ => (2 * Real.pi)⁻¹ * Real.exp (-((q.1 ^ 2 + q.2 ^ 2) / 2)))
            (polarCoord.symm p) =
        ∫ p in Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (-Real.pi) Real.pi,
          (p.1 * Real.exp (-(p.1 ^ 2 / 2))) *
            ((2 * Real.pi)⁻¹ * A.indicator (fun _ => (1 : ℝ)) p.2) := by
    rw [polarCoord_target]
    refine MeasureTheory.setIntegral_congr_fun (measurableSet_Ioi.prod measurableSet_Ioo) fun p hp => ?_
    rcases p with ⟨r, φ⟩
    have hr : 0 < r := hp.1
    rw [polarCoord_symm_apply, smul_eq_mul]
    have hmem : (r * Real.cos φ, r * Real.sin φ) ∈ W ↔ φ ∈ A := by
      simp only [W, A, Set.mem_ofPred_eq]
      have h2 : Real.cos θ * (r * Real.cos φ) + Real.sin θ * (r * Real.sin φ) =
          r * Real.cos (φ - θ) := by
        rw [Real.cos_sub]; ring
      rw [h2, mul_pos_iff_of_pos_left hr, mul_pos_iff_of_pos_left hr]
    have hsq : (r * Real.cos φ) ^ 2 + (r * Real.sin φ) ^ 2 = r ^ 2 := by
      have hc := Real.cos_sq_add_sin_sq φ
      calc (r * Real.cos φ) ^ 2 + (r * Real.sin φ) ^ 2
          = r ^ 2 * (Real.cos φ ^ 2 + Real.sin φ ^ 2) := by ring
        _ = r ^ 2 * 1 := by rw [hc]
        _ = r ^ 2 := mul_one _
    by_cases hφ : φ ∈ A
    · rw [Set.indicator_of_mem (hmem.mpr hφ), Set.indicator_of_mem hφ, hsq]
      ring
    · rw [Set.indicator_of_notMem (mt hmem.mp hφ), Set.indicator_of_notMem hφ]
      ring
  rw [hpolar, Measure.volume_eq_prod,
      MeasureTheory.setIntegral_prod_mul (fun r : ℝ => r * Real.exp (-(r ^ 2 / 2)))
        (fun φ : ℝ => (2 * Real.pi)⁻¹ * A.indicator (fun _ => (1 : ℝ)) φ)
        (Set.Ioi (0 : ℝ)) (Set.Ioo (-Real.pi) Real.pi),
      gaussian_radial_integral, one_mul, integral_const_mul,
      MeasureTheory.setIntegral_congr_set MeasureTheory.Ioo_ae_eq_Ioc, angular_cut_measure h0 hπ]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  field_simp

private lemma stdGaussian_cut_prob {N : ℕ} {u w : SDPVector N}
    (hu : u ⬝ᵥ u = 1) (hw : w ⬝ᵥ w = 1) :
    ((stdGaussian N)
      {r : SDPVector N | (if 0 < u ⬝ᵥ r then (1 : Fin 2) else 0) ≠
        (if 0 < w ⬝ᵥ r then (1 : Fin 2) else 0)}).toReal =
      Real.arccos (u ⬝ᵥ w) / Real.pi := by
  have hset :
      {r : SDPVector N | (if 0 < u ⬝ᵥ r then (1 : Fin 2) else 0) ≠
        (if 0 < w ⬝ᵥ r then (1 : Fin 2) else 0)} =
      {r : SDPVector N | (0 < u ⬝ᵥ r) ≠ (0 < w ⬝ᵥ r)} := by
    ext r
    simp only [Set.mem_ofPred_eq]
    by_cases h1 : 0 < u ⬝ᵥ r <;> by_cases h2 : 0 < w ⬝ᵥ r <;> simp [h1, h2]
  rw [hset]
  set c : ℝ := u ⬝ᵥ w
  have hsub_nn : 0 ≤ (u - w) ⬝ᵥ (u - w) :=
    Finset.sum_nonneg fun k _ => mul_self_nonneg _
  have hadd_nn : 0 ≤ (u + w) ⬝ᵥ (u + w) :=
    Finset.sum_nonneg fun k _ => mul_self_nonneg _
  have hsub_eq : (u - w) ⬝ᵥ (u - w) = 2 - 2 * c := by
    simp only [sub_dotProduct, dotProduct_sub, hu, hw, dotProduct_comm w u, c]; ring
  have hadd_eq : (u + w) ⬝ᵥ (u + w) = 2 + 2 * c := by
    simp only [add_dotProduct, dotProduct_add, hu, hw, dotProduct_comm w u, c]; ring
  have hc_lo : -1 ≤ c := by linarith
  have hc_hi : c ≤ 1 := by linarith
  by_cases h1 : c = 1
  · have huw : u = w := by
      funext k
      have h0 : ∑ i : Fin N, (u i - w i) ^ 2 = 0 := by
        have := hsub_eq; rw [h1] at this
        simpa [dotProduct, sq] using this
      have hk := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => sq_nonneg (u i - w i))).mp h0 k (Finset.mem_univ k)
      linarith [sq_eq_zero_iff.mp hk]
    subst huw
    simp [h1]
  · by_cases hm1 : c = -1
    · have huw : w = -u := by
        funext k
        have h0 : ∑ i : Fin N, (u i + w i) ^ 2 = 0 := by
          have := hadd_eq; rw [hm1] at this
          simpa [dotProduct, sq] using this
        have hk := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => sq_nonneg (u i + w i))).mp h0 k (Finset.mem_univ k)
        have hsum0 : u k + w k = 0 := sq_eq_zero_iff.mp hk
        simp only [Pi.neg_apply]; linarith
      subst huw
      have hsub : {r : SDPVector N | u ⬝ᵥ r = 0}ᶜ ⊆
          {r : SDPVector N | (0 < u ⬝ᵥ r) ≠ (0 < (-u) ⬝ᵥ r)} := by
        intro r hr
        simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, neg_dotProduct] at hr ⊢
        rcases lt_or_gt_of_ne hr with hlt | hgt
        · intro hiff; exact not_lt.mpr hlt.le (hiff.mpr (neg_pos.mpr hlt))
        · intro hiff; exact not_lt.mpr (neg_lt_zero.mpr hgt).le (hiff.mp hgt)
      have hzero : (stdGaussian N) {r : SDPVector N | u ⬝ᵥ r = 0} = 0 := by
        have hmeas : Measurable (fun r : SDPVector N => u ⬝ᵥ r) := (dotProduct_continuous u).measurable
        have hpre : {r : SDPVector N | u ⬝ᵥ r = 0} = (fun r => u ⬝ᵥ r) ⁻¹' ({0} : Set ℝ) := rfl
        rw [hpre, ← Measure.map_apply hmeas (measurableSet_singleton 0),
            map_dotProduct_stdGaussian hu, gaussianReal_of_var_ne_zero 0 one_ne_zero,
            withDensity_apply _ (measurableSet_singleton 0), Measure.restrict_singleton,
            Real.volume_singleton]
        simp
      have hmeas0 : MeasurableSet {r : SDPVector N | u ⬝ᵥ r = 0} :=
        (isClosed_eq (dotProduct_continuous u) continuous_const).measurableSet
      have hcompl : (stdGaussian N) {r : SDPVector N | u ⬝ᵥ r = 0}ᶜ = 1 := by
        rw [prob_compl_eq_one_sub hmeas0, hzero, tsub_zero]
      have hmeas1 : (stdGaussian N) {r : SDPVector N | (0 < u ⬝ᵥ r) ≠ (0 < (-u) ⬝ᵥ r)} = 1 :=
        le_antisymm prob_le_one (hcompl ▸ measure_mono hsub)
      rw [hmeas1, ENNReal.toReal_one, show c = -1 from hm1, Real.arccos_neg_one, div_self Real.pi_ne_zero]
    · set θ : ℝ := Real.arccos c
      have hθ0 : 0 ≤ θ := Real.arccos_nonneg c
      have hθπ : θ ≤ Real.pi := Real.arccos_le_pi c
      have hcos : Real.cos θ = c := Real.cos_arccos hc_lo hc_hi
      have hsin_eq : Real.sin θ = Real.sqrt (1 - c ^ 2) := Real.sin_arccos c
      have h1c2 : 0 < 1 - c ^ 2 := by
        have hlt1 : c < 1 := lt_of_le_of_ne hc_hi h1
        have hgt1 : -1 < c := lt_of_le_of_ne hc_lo (Ne.symm hm1)
        nlinarith
      have hsin_pos : 0 < Real.sin θ := by rw [hsin_eq]; exact Real.sqrt_pos.mpr h1c2
      set s : ℝ := Real.sin θ
      let u' : SDPVector N := s⁻¹ • (w - c • u)
      have hortho : u ⬝ᵥ u' = 0 := by
        simp only [u', dotProduct_smul, dotProduct_sub, smul_eq_mul, hu, mul_one]
        change s⁻¹ * (c - c) = 0
        ring
      have hu' : u' ⬝ᵥ u' = 1 := by
        simp only [u', smul_dotProduct, dotProduct_smul, sub_dotProduct, dotProduct_sub,
          smul_eq_mul, hu, hw, dotProduct_comm w u]
        have hs2 : s ^ 2 = 1 - c ^ 2 := by rw [show s = Real.sqrt (1 - c ^ 2) from hsin_eq, Real.sq_sqrt h1c2.le]
        have hne : s ≠ 0 := hsin_pos.ne'
        change s⁻¹ * (s⁻¹ * (1 - c * c) - c * (s⁻¹ * (c - c * 1))) = 1
        field_simp
        nlinarith [hs2]
      have hw_dot : ∀ r : SDPVector N, w ⬝ᵥ r = Real.cos θ * (u ⬝ᵥ r) + Real.sin θ * (u' ⬝ᵥ r) := by
        intro r
        simp only [u', smul_dotProduct, sub_dotProduct, smul_eq_mul, hcos]
        have hne : s ≠ 0 := hsin_pos.ne'
        change w ⬝ᵥ r = c * (u ⬝ᵥ r) + s * (s⁻¹ * (w ⬝ᵥ r - c * (u ⬝ᵥ r)))
        field_simp
        ring
      set W : Set (ℝ × ℝ) := {p : ℝ × ℝ | (0 < p.1) ≠ (0 < Real.cos θ * p.1 + Real.sin θ * p.2)}
      have hW_meas : MeasurableSet W := by
        have h1' : MeasurableSet {p : ℝ × ℝ | 0 < p.1} :=
          (isOpen_lt continuous_const continuous_fst).measurableSet
        have h2' : MeasurableSet {p : ℝ × ℝ | 0 < Real.cos θ * p.1 + Real.sin θ * p.2} :=
          (isOpen_lt continuous_const
            ((continuous_const.mul continuous_fst).add (continuous_const.mul continuous_snd))).measurableSet
        have hEq : W = ({p : ℝ × ℝ | 0 < p.1} \ {p : ℝ × ℝ | 0 < Real.cos θ * p.1 + Real.sin θ * p.2}) ∪
            ({p : ℝ × ℝ | 0 < Real.cos θ * p.1 + Real.sin θ * p.2} \ {p : ℝ × ℝ | 0 < p.1}) := by
          ext p; simp only [W, Set.mem_ofPred_eq, Set.mem_union, Set.mem_sdiff, ne_eq, eq_iff_iff]; tauto
        rw [hEq]
        exact (h1'.diff h2').union (h2'.diff h1')
      have hpre : {r : SDPVector N | (0 < u ⬝ᵥ r) ≠ (0 < w ⬝ᵥ r)} =
          (fun r : SDPVector N => (u ⬝ᵥ r, u' ⬝ᵥ r)) ⁻¹' W := by
        ext r; simp only [Set.mem_preimage, W, Set.mem_ofPred_eq, hw_dot r]
      have hT_meas : Measurable (fun r : SDPVector N => (u ⬝ᵥ r, u' ⬝ᵥ r)) :=
        ((dotProduct_continuous u).prodMk (dotProduct_continuous u')).measurable
      rw [hpre, ← Measure.map_apply hT_meas hW_meas, map_pair_stdGaussian hu hu' hortho,
          gaussian_2d_cut_prob hθ0 hθπ]

private lemma alphaGW_mul_le_arccos {t : ℝ} (ht1 : -1 ≤ t) (ht2 : t ≤ 1) :
    alphaGW * (1 / 2 - t / 2) ≤ Real.arccos t / Real.pi := by
  by_cases h1 : t = 1
  · subst h1; simp
  · have htlt : t < 1 := lt_of_le_of_ne ht2 h1
    have hden : 0 < 1 / 2 - t / 2 := by linarith
    rw [← le_div_iff₀ hden]
    unfold alphaGW
    refine csInf_le ?_ ⟨t, ⟨ht1, htlt⟩, rfl⟩
    refine ⟨0, ?_⟩
    rintro y ⟨x, ⟨hx1, hx2⟩, rfl⟩
    exact div_nonneg (div_nonneg (Real.arccos_nonneg x) Real.pi_pos.le) (by linarith)

end QMaxCutSDPPortLem5

open QMaxCutSDP.Rounding

theorem solution {n N : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (v : SDPVec n N) (hv : IsSFeasible v) (i j : Fin n)
    (hij : G.Adj i j) :
    alphaGW / 3 * (2 + gammaE v i j) ≤
      (1 / 3 : ℝ) * ∑ a : Fin 3,
        ((stdGaussian N) {r | bits v a r i ≠ bits v a r j}).toReal := by
  have hne : i ≠ j := G.ne_of_adj hij
  have hterm : ∀ a : Fin 3,
      alphaGW * (1 / 2 - (v.vij i j a ⬝ᵥ v.v0) / 2) ≤
        ((stdGaussian N) {r | bits v a r i ≠ bits v a r j}).toReal := by
    intro a
    have hprob := QMaxCutSDPPortLem5.stdGaussian_cut_prob (hv.2.1 i a) (hv.2.1 j a)
    change _ ≤ ((stdGaussian N)
      {r : SDPVector N | (if 0 < v.vi i a ⬝ᵥ r then (1 : Fin 2) else 0) ≠
        (if 0 < v.vi j a ⬝ᵥ r then (1 : Fin 2) else 0)}).toReal
    rw [hprob, hv.2.2.2.2.1 i j a hne]
    have hu := hv.2.2.2.1 i j a hne
    have hv0 := hv.1
    have hsub_nn : 0 ≤ (v.vij i j a - v.v0) ⬝ᵥ (v.vij i j a - v.v0) :=
      Finset.sum_nonneg fun k _ => mul_self_nonneg _
    have hadd_nn : 0 ≤ (v.vij i j a + v.v0) ⬝ᵥ (v.vij i j a + v.v0) :=
      Finset.sum_nonneg fun k _ => mul_self_nonneg _
    have h1 : (v.vij i j a - v.v0) ⬝ᵥ (v.vij i j a - v.v0) = 2 - 2 * (v.vij i j a ⬝ᵥ v.v0) := by
      simp only [sub_dotProduct, dotProduct_sub, hu, hv0, dotProduct_comm v.v0]; ring
    have h2 : (v.vij i j a + v.v0) ⬝ᵥ (v.vij i j a + v.v0) = 2 + 2 * (v.vij i j a ⬝ᵥ v.v0) := by
      simp only [add_dotProduct, dotProduct_add, hu, hv0, dotProduct_comm v.v0]; ring
    exact QMaxCutSDPPortLem5.alphaGW_mul_le_arccos (by linarith) (by linarith)
  have hsum_le := Finset.sum_le_sum fun a (_ : a ∈ Finset.univ) => hterm a
  have hsum_lhs :
      ∑ a : Fin 3, alphaGW * (1 / 2 - (v.vij i j a ⬝ᵥ v.v0) / 2) =
        alphaGW * (3 / 2 - (vEdge v i j ⬝ᵥ v.v0) / 2) := by
    rw [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin,
        nsmul_eq_mul, ← Finset.sum_div]
    have hve : ∑ a : Fin 3, v.vij i j a ⬝ᵥ v.v0 = vEdge v i j ⬝ᵥ v.v0 := by
      unfold vEdge
      rw [sum_dotProduct]
    rw [hve]
    ring
  have heq19 := (eq_19 v hv i j hne).1
  rw [hsum_lhs] at hsum_le
  have hident : alphaGW / 3 * (2 + gammaE v i j) =
      (1 / 3 : ℝ) * (alphaGW * (3 / 2 - (vEdge v i j ⬝ᵥ v.v0) / 2)) := by
    rw [heq19]; ring
  rw [hident]
  exact mul_le_mul_of_nonneg_left hsum_le (by norm_num)
