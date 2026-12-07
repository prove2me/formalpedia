-- Prove2me | solution 1 for AlwaysValidInference.Efficiency.theorem_2
-- status  : ACCEPTED   (disprove)
-- author  : @pets
-- created : 2026-12-07T18:45:30.081827+00:00
-- url     : https://prove2.me/submissions/2c8898f9-f8de-47b4-b06f-4a0d97d50203

import Mathlib
import Definitions.hex_09.hex_8b.Def_AlwaysValidInference_Efficiency_Efficiency

universe u

open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace AlwaysValidInference.Efficiency

/-- A competitor with no external randomness which takes one observation and
never rejects. -/
def oneObservationAccept (Ω : Type*) : DecisionRule Ω :=
  ⟨fun _ => 1, fun _ => false⟩

theorem oneObservationAccept_admissible {Ω : Type*} [MeasurableSpace Ω]
    (E : Model Ω) : Admissible E (oneObservationAccept Ω) := by
  classical
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · intro ω
    simp [oneObservationAccept]
  · intro n
    by_cases h : (1 : ℕ∞) ≤ (n : ℕ∞)
    · simpa [oneObservationAccept, h] using (@MeasurableSet.univ Ω (E.history n))
    · simpa [oneObservationAccept, h] using (@MeasurableSet.empty Ω (E.history n))
  · exact measurable_const
  · intro n
    simpa [oneObservationAccept] using (@MeasurableSet.empty Ω (E.history n))
  · intro θ hθ
    exact Filter.Eventually.of_forall (fun _ _ => rfl)

theorem oneObservationAccept_power {Ω : Type*} [MeasurableSpace Ω]
    (E : Model Ω) (θ : ℝ) : power E (oneObservationAccept Ω) θ = 0 := by
  simp [power, oneObservationAccept]

theorem oneObservationAccept_feasible {Ω : Type*} [MeasurableSpace Ω]
    (E : Model Ω) (H : MixingDistribution E.family.domain) (α : ℝ)
    (M : ℕ) (hM : 1 ≤ M)
    (hnever : ∀ ω, (truncatedMSPRT E H α M).reject ω = false) :
    Feasible E H α M (oneObservationAccept Ω) := by
  refine ⟨oneObservationAccept_admissible E, ?_, ?_, ?_⟩
  · intro θ hθ
    exact Filter.Eventually.of_forall (fun _ => by
      change (1 : ℕ∞) ≤ (M : ℕ∞)
      exact_mod_cast hM)
  · rw [oneObservationAccept_power]
    exact bot_le
  · intro θ hθ hne
    rw [oneObservationAccept_power]
    simp [power, hnever]

#print axioms oneObservationAccept_feasible

end AlwaysValidInference.Efficiency

namespace AlwaysValidInference.Efficiency

theorem crossingTime_gt_of_bound {Ω : Type*} [MeasurableSpace Ω]
    (E : Model Ω) (H : MixingDistribution E.family.domain) (α : ℝ)
    (M : ℕ) (ω : Ω)
    (h : ∀ n : ℕ, 1 ≤ n → n ≤ M →
      mixtureRatio E H n ω < ENNReal.ofReal (1 / α)) :
    (M : ℕ∞) < crossingTime E H α ω := by
  have hc : ((M + 1 : ℕ) : ℕ∞) ≤ crossingTime E H α ω := by
    apply le_sInf
    rintro _ ⟨n, hn, rfl, hratio⟩
    have hh : ¬ n ≤ M := fun hnM => (not_le_of_gt (h n hn hnM)) hratio
    exact_mod_cast (show M + 1 ≤ n by omega)
  exact lt_of_lt_of_le (by exact_mod_cast (Nat.lt_succ_self M)) hc

theorem oneObservationAccept_runLength {Ω : Type*} [MeasurableSpace Ω]
    (E : Model Ω) (θ : ℝ) (hθ : θ ∈ E.family.domain) (M : ℕ) :
    runLength E (oneObservationAccept Ω) θ M = 1 / (M : ℝ≥0∞) := by
  haveI : IsProbabilityMeasure (E.law θ) := E.probability θ hθ
  simp [runLength, oneObservationAccept, timeValue, lintegral_const]

theorem truncatedMSPRT_runLength_of_noCrossing {Ω : Type*} [MeasurableSpace Ω]
    (E : Model Ω) (H : MixingDistribution E.family.domain) (α : ℝ) (M : ℕ)
    (hM : 1 ≤ M) (θ : ℝ) (hθ : θ ∈ E.family.domain)
    (h : ∀ ω, (M : ℕ∞) < crossingTime E H α ω) :
    runLength E (truncatedMSPRT E H α M) θ M = 1 := by
  haveI : IsProbabilityMeasure (E.law θ) := E.probability θ hθ
  have he : (M : ℝ≥0∞) ≠ 0 := by exact_mod_cast (show M ≠ 0 by omega)
  have he' : (M : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
  have hx : (fun ω => timeValue ((truncatedMSPRT E H α M).time ω)) =
      (fun _ => (M : ℝ≥0∞)) := by
    funext ω
    simp [truncatedMSPRT, min_eq_right (h ω).le, timeValue]
  rw [runLength, hx, lintegral_const, measure_univ, mul_one]
  exact ENNReal.div_self he he'

theorem efficiency_le_reciprocal_of_noCrossing {Ω : Type*} [MeasurableSpace Ω]
    (E : Model Ω) (H : MixingDistribution E.family.domain) (α : ℝ) (M : ℕ)
    (hM : 1 ≤ M) (θ : ℝ) (hθ : θ ∈ E.family.domain) (hne : θ ≠ E.null)
    (h : ∀ ω, (M : ℕ∞) < crossingTime E H α ω) :
    efficiency E H α M ≤ 1 / (M : ℝ≥0∞) := by
  have hn : ∀ ω, (truncatedMSPRT E H α M).reject ω = false := by
    intro ω
    simp [truncatedMSPRT, not_le_of_gt (h ω)]
  let R : {R : DecisionRule Ω // Feasible E H α M R} :=
    ⟨oneObservationAccept Ω, oneObservationAccept_feasible E H α M hM hn⟩
  let a : {θ : ℝ // θ ∈ E.family.domain ∧ θ ≠ E.null} := ⟨θ, hθ, hne⟩
  have H' := le_trans
    (iInf_le (fun R : {R : DecisionRule Ω // Feasible E H α M R} =>
      ⨅ b : {θ : ℝ // θ ∈ E.family.domain ∧ θ ≠ E.null},
        runLength E R.val b.val M / runLength E (truncatedMSPRT E H α M) b.val M) R)
    (iInf_le (fun b : {θ : ℝ // θ ∈ E.family.domain ∧ θ ≠ E.null} =>
        runLength E R.val b.val M / runLength E (truncatedMSPRT E H α M) b.val M) a)
  change efficiency E H α M ≤
    runLength E (oneObservationAccept Ω) θ M /
      runLength E (truncatedMSPRT E H α M) θ M at H'
  rw [oneObservationAccept_runLength E θ hθ M,
    truncatedMSPRT_runLength_of_noCrossing E H α M hM θ hθ h, div_one] at H'
  exact H'

#print axioms crossingTime_gt_of_bound
#print axioms efficiency_le_reciprocal_of_noCrossing

end AlwaysValidInference.Efficiency

namespace AlwaysValidInference.Efficiency

theorem mixture_law_mass {D : Set ℝ} (H : MixingDistribution D) :
    H.law Set.univ = 1 := by
  rw [MixingDistribution.law, withDensity_apply _ MeasurableSet.univ]
  simpa only [Measure.restrict_univ] using H.normalized

theorem mixtureRatio_bound {Ω : Type*} [MeasurableSpace Ω]
    (E : Model Ω) (H : MixingDistribution E.family.domain)
    (n : ℕ) (ω : Ω) (L : ℝ)
    (h : ∀ θ ∈ E.family.domain,
      (n : ℝ) * ((θ - E.null) * sampleMean E n ω -
        (E.family.cumulant θ - E.family.cumulant E.null)) ≤ L) :
    mixtureRatio E H n ω ≤ ENNReal.ofReal (Real.exp L) := by
  have hd : ∀ᵐ θ ∂H.law, θ ∈ E.family.domain := by
    exact (withDensity_absolutelyContinuous _ _).ae_le
      (ae_restrict_mem E.openDomain.measurableSet)
  unfold mixtureRatio
  calc
    _ ≤ ∫⁻ _θ, ENNReal.ofReal (Real.exp L) ∂H.law := by
      apply lintegral_mono_ae
      filter_upwards [hd] with θ hθ
      exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (h θ hθ))
    _ = _ := by rw [lintegral_const, mixture_law_mass, mul_one]

theorem short_horizon_bound {Ω : Type*} [MeasurableSpace Ω]
    (E : Model Ω) (H : MixingDistribution E.family.domain)
    (α C θ : ℝ) (M : ℕ) (hM : 1 ≤ M) (hC : 0 ≤ C)
    (hθ : θ ∈ E.family.domain) (hne : θ ≠ E.null)
    (hsmall : Real.exp (C * M) < 1 / α)
    (hone : ∀ n : ℕ, ∀ ω θ, θ ∈ E.family.domain →
      ((θ - E.null) * sampleMean E n ω -
        (E.family.cumulant θ - E.family.cumulant E.null)) ≤ C) :
    efficiency E H α M ≤ 1 / (M : ℝ≥0∞) := by
  apply efficiency_le_reciprocal_of_noCrossing E H α M hM θ hθ hne
  intro ω
  apply crossingTime_gt_of_bound
  intro n hn hnM
  apply lt_of_le_of_lt (mixtureRatio_bound E H n ω (C * M) ?_)
    ((ENNReal.ofReal_lt_ofReal_iff_of_nonneg (Real.exp_pos _).le).mpr hsmall)
  intro x hx
  have hab : (n : ℝ) ≤ M := by exact_mod_cast hnM
  calc
    _ ≤ (n : ℝ) * C := mul_le_mul_of_nonneg_left (hone n ω x hx) (by positivity)
    _ ≤ (M : ℝ) * C := mul_le_mul_of_nonneg_right hab hC
    _ = C * M := mul_comm _ _

#print axioms mixtureRatio_bound
#print axioms short_horizon_bound

end AlwaysValidInference.Efficiency

namespace AlwaysValidInference.Efficiency

theorem cannot_tendsto_one_of_small_efficiency (f : ℕ → ℝ≥0∞)
    (hf : ∀ᶠ k in atTop, f k ≤ 1 / ((k + 1 : ℕ) : ℝ≥0∞)) :
    ¬ Tendsto f atTop (𝓝 1) := by
  intro hv
  have he : ∀ᶠ k in atTop, f k ∈ Set.Iic (1 / 2 : ℝ≥0∞) := by
    filter_upwards [hf, eventually_ge_atTop (1 : ℕ)] with k hk hkp
    refine le_trans hk ?_
    have hden : 2 ≤ ((k + 1 : ℕ) : ℝ≥0∞) := by
      exact_mod_cast (show 2 ≤ k + 1 by omega)
    exact ENNReal.div_le_div_left hden 1
  have hb : (1 : ℝ≥0∞) ∈ Set.Iic (1 / 2 : ℝ≥0∞) :=
    isClosed_Iic.mem_of_tendsto hv he
  norm_num at hb

#print axioms cannot_tendsto_one_of_small_efficiency

end AlwaysValidInference.Efficiency

namespace AlwaysValidInference.Efficiency

/-- The sublogarithmic horizon in the stated target cannot yield convergence
to one when the per-sample log likelihood is uniformly bounded. -/
theorem short_horizon_sequence {Ω : Type*} [MeasurableSpace Ω]
    (E : Model Ω) (H : MixingDistribution E.family.domain)
    (C θ : ℝ) (hC : 0 ≤ C) (hθ : θ ∈ E.family.domain) (hne : θ ≠ E.null)
    (hone : ∀ n : ℕ, ∀ ω x, x ∈ E.family.domain →
      ((x - E.null) * sampleMean E n ω -
        (E.family.cumulant x - E.family.cumulant E.null)) ≤ C) :
    ∃ (α : ℕ → ℝ) (M : ℕ → ℕ),
      (∀ k, α k ∈ Ioo (0 : ℝ) 1) ∧ (∀ k, 1 ≤ M k) ∧
      Tendsto α atTop (𝓝 0) ∧ Tendsto M atTop atTop ∧
      (∃ K : ℝ, 0 < K ∧ ∀ᶠ k in atTop, (M k : ℝ) ≤ K * Real.log (1 / α k)) ∧
      ¬ Tendsto (fun k => efficiency E H (α k) (M k)) atTop (𝓝 1) := by
  let M : ℕ → ℕ := fun k => k + 1
  let z : ℕ → ℝ := fun k => ((C + 1) * (M k : ℝ)) * (M k : ℝ)
  let α : ℕ → ℝ := fun k => Real.exp (-z k)
  have hM : ∀ k, 1 ≤ M k := by intro k; dsimp [M]; omega
  have hm : ∀ k, (1 : ℝ) ≤ M k := by intro k; exact_mod_cast hM k
  have hmiddle (k : ℕ) : (C + 1) * (M k : ℝ) ≤ z k := by
    have hp : 0 ≤ (C + 1) * (M k : ℝ) :=
      mul_nonneg (by linarith) (by linarith [hm k])
    dsimp [z]
    nlinarith only [mul_nonneg hp (sub_nonneg.mpr (hm k))]
  have hzm (k : ℕ) : (M k : ℝ) ≤ z k := by
    apply le_trans _ (hmiddle k)
    nlinarith only [mul_nonneg hC (show 0 ≤ (M k : ℝ) by linarith [hm k])]
  have hsmall (k : ℕ) : C * (M k : ℝ) < z k := by
    apply lt_of_lt_of_le _ (hmiddle k)
    linarith [hm k]
  have hα : ∀ k, α k ∈ Ioo (0 : ℝ) 1 := by
    intro k
    refine ⟨Real.exp_pos _, ?_⟩
    change Real.exp (-z k) < 1
    rw [← Real.exp_zero]
    exact Real.exp_lt_exp.mpr (by linarith [hm k, hzm k])
  have hinv (k : ℕ) : 1 / α k = Real.exp (z k) := by
    change 1 / Real.exp (-z k) = Real.exp (z k)
    rw [one_div, ← Real.exp_neg, neg_neg]
  have hMt : Tendsto M atTop atTop := by
    apply tendsto_atTop.2
    intro n
    filter_upwards [eventually_ge_atTop n] with k hk
    dsimp [M]
    omega
  have hMrt : Tendsto (fun k => (M k : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hMt
  have hzt : Tendsto z atTop atTop := by
    apply tendsto_atTop.2
    intro b
    filter_upwards [tendsto_atTop.1 hMrt b] with k hk
    exact hk.trans (hzm k)
  have hαt : Tendsto α atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp hzt)
  refine ⟨α, M, hα, hM, hαt, hMt, ⟨1, by norm_num, ?_⟩, ?_⟩
  · exact Eventually.of_forall (fun k => by rw [hinv k, Real.log_exp, one_mul]; exact hzm k)
  · apply cannot_tendsto_one_of_small_efficiency
    exact Eventually.of_forall (fun k => by
      have ha : Real.exp (C * M k) < 1 / α k := by
        rw [hinv k]
        exact Real.exp_lt_exp.mpr (hsmall k)
      exact short_horizon_bound E H (α k) C θ (M k) (hM k) hC hθ hne ha hone)

#print axioms short_horizon_sequence

end AlwaysValidInference.Efficiency

open ProbabilityTheory
open scoped unitInterval

namespace AlwaysValidInference.Efficiency.BernoulliWitness

noncomputable def logZ (z : ℝ) : ℝ := Real.log (1 + Real.exp z)
noncomputable def logistic (z : ℝ) : ℝ := Real.exp z / (1 + Real.exp z)

theorem logistic_pos (z : ℝ) : 0 < logistic z := by
  unfold logistic
  positivity

theorem logistic_lt_one (z : ℝ) : logistic z < 1 := by
  unfold logistic
  apply (div_lt_iff₀ (by positivity : 0 < 1 + Real.exp z)).2
  linarith

theorem logZ_deriv (z : ℝ) : HasDerivAt logZ (logistic z) z := by
  have H := (Real.hasDerivAt_exp z).const_add 1
  unfold logZ logistic
  exact H.log (by positivity : 1 + Real.exp z ≠ 0)

theorem logistic_deriv (z : ℝ) :
    HasDerivAt logistic (Real.exp z / (1 + Real.exp z) ^ 2) z := by
  have H := (Real.hasDerivAt_exp z).div ((Real.hasDerivAt_exp z).const_add 1)
    (by positivity : 1 + Real.exp z ≠ 0)
  have he : Real.exp z * (1 + Real.exp z) - Real.exp z * Real.exp z = Real.exp z := by ring
  rw [he] at H
  unfold logistic
  exact H

theorem logZ_deriv_eq : deriv logZ = logistic :=
  funext fun z => (logZ_deriv z).deriv

theorem logZ_curvature (z : ℝ) :
    deriv (deriv logZ) z = logistic z * (1 - logistic z) := by
  rw [logZ_deriv_eq, (logistic_deriv z).deriv]
  unfold logistic
  field_simp [show 1 + Real.exp z ≠ 0 by positivity]
  <;> ring

noncomputable def family : ChenPrivatePricing.General.ExponentialFamily where
  reference := Measure.dirac (0 : ℝ) + Measure.dirac (1 : ℝ)
  domain := Ioo (-1 : ℝ) 1
  zeta := 1
  cumulant := logZ
  baseLogDensity := fun _ => 0

theorem family_density_zero (z : ℝ) : family.density z 0 = 1 - logistic z := by
  simp only [ChenPrivatePricing.General.ExponentialFamily.density, family, zero_mul,
    zero_sub, one_mul, add_zero, logZ, Real.exp_neg,
    Real.exp_log (by positivity : 0 < 1 + Real.exp z), logistic]
  field_simp [show 1 + Real.exp z ≠ 0 by positivity]
  <;> ring

theorem family_density_one (z : ℝ) : family.density z 1 = logistic z := by
  simp [ChenPrivatePricing.General.ExponentialFamily.density, family, logZ, logistic,
    Real.exp_sub, Real.exp_log (by positivity : 0 < 1 + Real.exp z)]

theorem family_normalized : family.Normalized := by
  intro z hz
  constructor
  · unfold ChenPrivatePricing.General.ExponentialFamily.density
    simp only [family, one_mul, add_zero]
    fun_prop
  · change (∫⁻ y, ENNReal.ofReal (family.density z y) ∂
        (Measure.dirac 0 + Measure.dirac 1)) = 1
    rw [lintegral_add_measure, lintegral_dirac, lintegral_dirac,
      family_density_zero, family_density_one,
      ← ENNReal.ofReal_add (sub_nonneg.mpr (logistic_lt_one z).le) (logistic_pos z).le]
    simp

#print axioms family_normalized
#print axioms logZ_curvature

end AlwaysValidInference.Efficiency.BernoulliWitness

namespace AlwaysValidInference.Efficiency.BernoulliWitness

theorem withDensity_on_dirac {α : Type*} [MeasurableSpace α] [MeasurableSingletonClass α]
    (x : α) (f : α → ℝ≥0∞) :
    (Measure.dirac x).withDensity f = f x • Measure.dirac x := by
  ext s hs
  rw [withDensity_apply f hs, Measure.smul_apply, smul_eq_mul,
    ← lintegral_indicator hs, lintegral_dirac]
  by_cases hx : x ∈ s <;> simp [Measure.dirac_apply' x hs, hx]

noncomputable def coin (z : ℝ) : Measure (ULift.{u} Bool) :=
  ENNReal.ofReal (logistic z) • Measure.dirac (ULift.up true) +
    ENNReal.ofReal (1 - logistic z) • Measure.dirac (ULift.up false)

instance coin_prob (z : ℝ) : IsProbabilityMeasure (coin.{u} z) where
  measure_univ := by
    simp [coin, Measure.smul_apply, smul_eq_mul, ← ENNReal.ofReal_add
      (logistic_pos z).le (sub_nonneg.mpr (logistic_lt_one z).le)]

def observe (b : ULift.{u} Bool) : ℝ := if b.down then 1 else 0
theorem measurable_observe : Measurable (@observe.{u}) := measurable_of_countable observe

theorem coin_real_law (z : ℝ) : (coin.{u} z).map observe = family.law z := by
  change _ = (Measure.dirac (0 : ℝ) + Measure.dirac (1 : ℝ)).withDensity
    (fun y => ENNReal.ofReal (family.density z y))
  rw [withDensity_add_measure, withDensity_on_dirac, withDensity_on_dirac]
  simp [coin, Measure.map_add _ _ measurable_observe, Measure.map_smul,
    observe, family_density_zero, family_density_one, add_comm]

noncomputable def observations (z : ℝ) : Measure (ℕ → ULift.{u} Bool) :=
  Measure.infinitePi (fun _ : ℕ => coin z)

theorem observe_marginal (z : ℝ) (i : ℕ) :
    (observations z).map (fun ω : ℕ → ULift.{u} Bool => observe (ω i)) = family.law z := by
  change (observations z).map (observe ∘ (fun ω : ℕ → ULift.{u} Bool => ω i)) = family.law z
  rw [← Measure.map_map measurable_observe (measurable_pi_apply i)]
  rw [observations, Measure.infinitePi_map_eval, coin_real_law]

theorem observe_independent (z : ℝ) :
    iIndepFun (fun i (ω : ℕ → ULift.{u} Bool) => observe (ω i)) (observations z) :=
  iIndepFun_infinitePi (P := fun _ : ℕ => coin z) (fun _ => measurable_observe)

#print axioms coin_real_law
#print axioms observe_marginal
#print axioms observe_independent

end AlwaysValidInference.Efficiency.BernoulliWitness

namespace AlwaysValidInference.Efficiency.BernoulliWitness

theorem family_fourth (z : ℝ) : Integrable (fun x : ℝ => |x| ^ 4) (family.law z) := by
  change Integrable _ ((Measure.dirac (0 : ℝ) + Measure.dirac (1 : ℝ)).withDensity
    (fun y => ENNReal.ofReal (family.density z y)))
  rw [withDensity_add_measure, withDensity_on_dirac, withDensity_on_dirac]
  exact (Integrable.smul_measure (integrable_dirac (by simp)) ENNReal.ofReal_ne_top).add_measure
    (Integrable.smul_measure (integrable_dirac (by simp)) ENNReal.ofReal_ne_top)

noncomputable def model : Model (ℕ → ULift.{u} Bool) where
  family := family
  unitScale := rfl
  zeroBaseLog := rfl
  normalized := family_normalized
  openDomain := isOpen_Ioo
  intervalDomain := ordConnected_Ioo
  null := 0
  null_mem := by change (0 : ℝ) ∈ Ioo (-1 : ℝ) 1; norm_num
  differentiable := fun z _ => (logZ_deriv z).differentiableAt
  twiceDifferentiable := by
    intro z hz
    change DifferentiableAt ℝ (deriv logZ) z
    rw [logZ_deriv_eq]
    exact (logistic_deriv z).differentiableAt
  curvature_pos := by
    intro z hz
    change 0 < deriv (deriv logZ) z
    rw [logZ_curvature]
    exact mul_pos (logistic_pos z) (sub_pos.mpr (logistic_lt_one z))
  fourthMoment := fun z _ => family_fourth z
  X := fun i ω => observe (ω i)
  measurable_X := fun i => measurable_observe.comp (measurable_pi_apply i)
  law := observations
  probability := fun z _ => inferInstanceAs (IsProbabilityMeasure (Measure.infinitePi (fun _ : ℕ => coin z)))
  independent := fun z _ => observe_independent z
  identical := fun z _ i => observe_marginal z i

theorem logistic_lipschitz : LipschitzWith 1 logistic := by
  apply lipschitzWith_of_nnnorm_deriv_le (fun z => (logistic_deriv z).differentiableAt)
  intro z
  change ‖deriv logistic z‖ ≤ (1 : ℝ)
  rw [(logistic_deriv z).deriv, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  apply (div_le_iff₀ (by positivity : 0 < (1 + Real.exp z) ^ 2)).2
  nlinarith [Real.exp_pos z, sq_nonneg (Real.exp z)]

theorem model_regular : model.{u}.Regular := by
  change AbsolutelyContinuousOnDomain (deriv (deriv logZ)) family.domain
  intro ε hε
  refine ⟨ε, hε, ?_⟩
  intro n a b hab hdisj hlen
  refine lt_of_le_of_lt (Finset.sum_le_sum (fun i _ => ?_)) hlen
  have ha := logistic_pos (a i)
  have hb := logistic_pos (b i)
  have hta := logistic_lt_one (a i)
  have htb := logistic_lt_one (b i)
  have hdist := logistic_lipschitz.dist_le_mul (b i) (a i)
  simp only [Real.dist_eq, NNReal.coe_one, one_mul] at hdist
  rw [abs_of_nonneg (sub_nonneg.mpr (hab i).2.2)] at hdist
  rw [logZ_curvature, logZ_curvature]
  have hid : logistic (b i) * (1 - logistic (b i)) -
      logistic (a i) * (1 - logistic (a i)) =
      (logistic (b i) - logistic (a i)) * (1 - logistic (b i) - logistic (a i)) := by ring
  rw [hid, abs_mul]
  have hfac : |1 - logistic (b i) - logistic (a i)| ≤ 1 :=
    abs_le.mpr ⟨by linarith, by linarith⟩
  exact (mul_le_of_le_one_right (abs_nonneg _) hfac).trans hdist

noncomputable def uniformMix : MixingDistribution model.{u}.family.domain where
  density := fun _ => 1 / 2
  continuous := continuousOn_const
  positive := by intro θ hθ; norm_num
  normalized := by
    change (∫⁻ _θ in Ioo (-1 : ℝ) 1, ENNReal.ofReal (1 / 2)) = 1
    rw [setLIntegral_const, Real.volume_Ioo, ← ENNReal.ofReal_mul (by norm_num : 0 ≤ (1 / 2 : ℝ))]
    norm_num

#print axioms model
#print axioms model_regular
#print axioms uniformMix

end AlwaysValidInference.Efficiency.BernoulliWitness

namespace AlwaysValidInference.Efficiency.BernoulliWitness

theorem observe_bounds (b : ULift.{u} Bool) : 0 ≤ observe b ∧ observe b ≤ 1 := by
  rcases b with ⟨b⟩
  cases b <;> norm_num [observe]

theorem sampleMean_bounds (n : ℕ) (ω : ℕ → ULift.{u} Bool) :
    0 ≤ sampleMean model.{u} n ω ∧ sampleMean model.{u} n ω ≤ 1 := by
  change 0 ≤ (∑ i ∈ Finset.range n, observe (ω i)) / (n : ℝ) ∧
    (∑ i ∈ Finset.range n, observe (ω i)) / (n : ℝ) ≤ 1
  constructor
  · exact div_nonneg (Finset.sum_nonneg fun i _ => (observe_bounds (ω i)).1) (by positivity)
  · by_cases hn : n = 0
    · simp [hn]
    · have hp : (0 : ℝ) < n := by exact_mod_cast (Nat.pos_of_ne_zero hn)
      apply (div_le_iff₀ hp).2
      have h := Finset.sum_le_sum (s := Finset.range n) (fun i _ => (observe_bounds (ω i)).2)
      simpa using h

theorem uniform_log_likelihood_bound (n : ℕ) (ω : ℕ → ULift.{u} Bool) (x : ℝ)
    (hx : x ∈ model.{u}.family.domain) :
    (x - model.{u}.null) * sampleMean model.{u} n ω -
      (model.{u}.family.cumulant x - model.{u}.family.cumulant model.{u}.null) ≤ 2 := by
  change x ∈ Ioo (-1 : ℝ) 1 at hx
  change (x - 0) * sampleMean model.{u} n ω - (logZ x - logZ 0) ≤ 2
  rw [sub_zero]
  have hs := sampleMean_bounds n ω
  have ht : x * sampleMean model.{u} n ω ≤ 1 := by
    calc
      _ ≤ 1 * sampleMean model.{u} n ω := mul_le_mul_of_nonneg_right hx.2.le hs.1
      _ ≤ 1 := by simpa using hs.2
  have hxz : 0 ≤ logZ x := by
    unfold logZ
    apply Real.log_nonneg
    linarith [Real.exp_pos x]
  have h0 : logZ 0 ≤ 1 := by
    unfold logZ
    rw [Real.exp_zero, show (1 + 1 : ℝ) = 2 by norm_num]
    linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)]
  linarith

end AlwaysValidInference.Efficiency.BernoulliWitness

namespace AlwaysValidInference.Efficiency

/-- Negation of the exact site statement, with the site assumptions unchanged. -/
theorem disproof :
    ¬ (∀ {Ω : Type u} [MeasurableSpace Ω] (E : Model Ω)
      (_ : E.Regular) (H : MixingDistribution E.family.domain)
      (α : ℕ → ℝ) (M : ℕ → ℕ),
      (∀ k, α k ∈ Ioo (0 : ℝ) 1) → (∀ k, 1 ≤ M k) →
      Tendsto α atTop (𝓝 0) → Tendsto M atTop atTop →
      (∃ C : ℝ, 0 < C ∧ ∀ᶠ k in atTop,
        (M k : ℝ) ≤ C * Real.log (1 / α k)) →
      Tendsto (fun k => efficiency E H (α k) (M k)) atTop (𝓝 1)) := by
  intro h
  open BernoulliWitness in
  obtain ⟨α, M, ha, hm, hat, hmt, hreg, hcontra⟩ :=
    short_horizon_sequence model.{u} uniformMix.{u} 2 (1 / 2)
      (by norm_num) (by change (1 / 2 : ℝ) ∈ Ioo (-1 : ℝ) 1; norm_num)
      (by change (1 / 2 : ℝ) ≠ 0; norm_num) uniform_log_likelihood_bound
  exact hcontra (@h (ℕ → ULift.{u} Bool) _ BernoulliWitness.model.{u} BernoulliWitness.model_regular
    BernoulliWitness.uniformMix.{u} α M ha hm hat hmt hreg)

#print axioms disproof

end AlwaysValidInference.Efficiency


open AlwaysValidInference.Efficiency in
theorem solution :
    ¬ (∀ {Ω : Type} [MeasurableSpace Ω] (E : Model Ω)
      (_ : E.Regular) (H : MixingDistribution E.family.domain)
      (α : ℕ → ℝ) (M : ℕ → ℕ),
      (∀ k, α k ∈ Ioo (0 : ℝ) 1) → (∀ k, 1 ≤ M k) →
      Tendsto α atTop (𝓝 0) → Tendsto M atTop atTop →
      (∃ C : ℝ, 0 < C ∧ ∀ᶠ k in atTop,
        (M k : ℝ) ≤ C * Real.log (1 / α k)) →
      Tendsto (fun k => efficiency E H (α k) (M k)) atTop (𝓝 1)) :=
  @AlwaysValidInference.Efficiency.disproof.{0}
#print axioms solution
