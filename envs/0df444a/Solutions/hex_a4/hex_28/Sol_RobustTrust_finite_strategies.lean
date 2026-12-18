-- Prove2me | solution 1 for RobustTrust.finite_strategies
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T07:43:09.295212+00:00
-- url     : https://prove2.me/submissions/bc50e00d-ed00-41e6-a50c-2c5199b1c673

import Mathlib
import Definitions.hex_fd.hex_1c.Def_RobustTrust_Model
open MeasureTheory ProbabilityTheory Set
namespace RobustTrust
set_option linter.unusedSectionVars false
variable {Ω : Type} [Fintype Ω]

/-- the finite measure on finite A given by weights -/
noncomputable def wMeasure {X : Type} [MeasurableSpace X] [Fintype X] (x : X → ℝ) : Measure X :=
  ∑ a, ENNReal.ofReal (x a) • Measure.dirac a

lemma wMeasure_real {X : Type} [MeasurableSpace X] [MeasurableSingletonClass X] [Fintype X]
    (x : X → ℝ) (hx : ∀ a, 0 ≤ x a) (a : X) : (wMeasure x).real {a} = x a := by
  classical
  simp only [wMeasure, Measure.real, Measure.coe_finset_sum, Finset.sum_apply, Measure.coe_smul,
    Pi.smul_apply, smul_eq_mul, Measure.dirac_apply' _ (measurableSet_singleton a),
    Set.indicator_apply, Set.mem_singleton_iff, Pi.one_apply]
  rw [Finset.sum_eq_single a]
  · simp [hx a]
  · intro b _ hb; simp [hb]
  · simp

lemma wMeasure_prob {X : Type} [MeasurableSpace X] [MeasurableSingletonClass X] [Fintype X]
    (x : X → ℝ) (hx : ∀ a, 0 ≤ x a) (h1 : ∑ a, x a = 1) : IsProbabilityMeasure (wMeasure x) := by
  constructor
  simp only [wMeasure, Measure.coe_finset_sum, Finset.sum_apply, Measure.coe_smul, Pi.smul_apply,
    measure_univ, smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun a _ => hx a), h1, ENNReal.ofReal_one]

/-- The payoff profile of a private strategy in a finite decision problem. -/
lemma payoffProfile_fin (D : DecisionProblem Ω) (hD : D.IsAdmissible) [Fintype D.Θ]
    [Fintype D.A] (σ : PrivStrat D) :
    payoffProfile D σ = fun ω => ∑ θ, (D.f ω).real {θ} * ∑ a, D.u a ω θ * (σ.1 θ).real {a} := by
  funext ω
  haveI := hD.2.1 ω
  haveI := σ.2
  simp only [payoffProfile]
  rw [integral_fintype (Integrable.of_finite)]
  congr 1; funext θ
  rw [integral_fintype (Integrable.of_finite)]
  simp only [smul_eq_mul]
  congr 1
  apply Finset.sum_congr rfl; intro a _; ring

/-- every stochastic matrix is a private strategy -/
noncomputable def matPriv (D : DecisionProblem Ω) [Fintype D.Θ] [Fintype D.A]
    (x : D.Θ → D.A → ℝ) (hx0 : ∀ θ a, 0 ≤ x θ a) (hx1 : ∀ θ, ∑ a, x θ a = 1) : PrivStrat D :=
  ⟨⟨fun θ => wMeasure (x θ), Measurable.of_discrete⟩,
    ⟨fun θ => wMeasure_prob (x θ) (hx0 θ) (hx1 θ)⟩⟩

lemma matPriv_real (D : DecisionProblem Ω) [Fintype D.Θ] [Fintype D.A]
    (x : D.Θ → D.A → ℝ) (hx0 : ∀ θ a, 0 ≤ x θ a) (hx1 : ∀ θ, ∑ a, x θ a = 1) (θ : D.Θ) (a : D.A) :
    ((matPriv D x hx0 hx1).1 θ).real {a} = x θ a :=
  wMeasure_real (x θ) (hx0 θ) a

/-- every measurable family of stochastic matrices is an agent strategy -/
noncomputable def matStrat (D : DecisionProblem Ω) [Fintype D.Θ] [Fintype D.A]
    (F : Belief Ω → D.Θ → D.A → ℝ) (hF : Measurable F) (hF0 : ∀ m θ a, 0 ≤ F m θ a)
    (hF1 : ∀ m θ, ∑ a, F m θ a = 1) : AgentStrat D :=
  ⟨⟨fun p => wMeasure (F p.1 p.2), by
      refine Measure.measurable_of_measurable_coe _ fun s hs => ?_
      refine measurable_from_prod_countable_left fun θ => ?_
      simp only [wMeasure, Measure.coe_finset_sum, Finset.sum_apply, Measure.coe_smul,
        Pi.smul_apply, smul_eq_mul]
      refine Finset.measurable_sum _ fun a _ => ?_
      refine Measurable.mul_const ?_ _
      exact ENNReal.measurable_ofReal.comp ((measurable_pi_apply a).comp
        ((measurable_pi_apply θ).comp hF))⟩,
    ⟨fun p => wMeasure_prob (F p.1 p.2) (hF0 p.1 p.2) (hF1 p.1 p.2)⟩⟩

lemma matStrat_real (D : DecisionProblem Ω) [Fintype D.Θ] [Fintype D.A]
    (F : Belief Ω → D.Θ → D.A → ℝ) (hF : Measurable F) (hF0 : ∀ m θ a, 0 ≤ F m θ a)
    (hF1 : ∀ m θ, ∑ a, F m θ a = 1) (m : Belief Ω) (θ : D.Θ) (a : D.A) :
    ((matStrat D F hF hF0 hF1).1 (m, θ)).real {a} = F m θ a :=
  wMeasure_real (F m θ) (hF0 m θ) a

lemma stratProfile_fin (D : DecisionProblem Ω) (hD : D.IsAdmissible) [Fintype D.Θ]
    [Fintype D.A] (σ : AgentStrat D) (m : Belief Ω) :
    stratProfile D σ m =
      fun ω => ∑ θ, (D.f ω).real {θ} * ∑ a, D.u a ω θ * (σ.1 (m, θ)).real {a} := by
  rw [stratProfile, payoffProfile_fin D hD]
  rfl

lemma priv_stoch (D : DecisionProblem Ω) [Fintype D.A] (σ : PrivStrat D) (θ : D.Θ) :
    (∀ a, 0 ≤ (σ.1 θ).real {a}) ∧ ∑ a, (σ.1 θ).real {a} = 1 := by
  haveI := σ.2
  refine ⟨fun a => measureReal_nonneg, ?_⟩
  rw [sum_measureReal_singleton]
  simp

end RobustTrust

open RobustTrust in
theorem solution {Ω : Type} [Fintype Ω] (D : DecisionProblem Ω) (hD : D.IsAdmissible)
    [Fintype D.Θ] [Fintype D.A] :
    (∀ σ : PrivStrat D, payoffProfile D σ =
        fun ω => ∑ θ, (D.f ω).real {θ} * ∑ a, D.u a ω θ * (σ.1 θ).real {a}) ∧
      (∀ (σ : PrivStrat D) (θ : D.Θ), (∀ a, 0 ≤ (σ.1 θ).real {a}) ∧ ∑ a, (σ.1 θ).real {a} = 1) ∧
      (∀ x : D.Θ → D.A → ℝ, (∀ θ a, 0 ≤ x θ a) → (∀ θ, ∑ a, x θ a = 1) →
        ∃ σ : PrivStrat D, ∀ θ a, (σ.1 θ).real {a} = x θ a) ∧
      (∀ F : Belief Ω → D.Θ → D.A → ℝ, Measurable F → (∀ m θ a, 0 ≤ F m θ a) →
        (∀ m θ, ∑ a, F m θ a = 1) →
        ∃ σ : AgentStrat D, ∀ m θ a, (σ.1 (m, θ)).real {a} = F m θ a) ∧
      ∀ (σ : AgentStrat D) (m : Belief Ω), stratProfile D σ m =
        fun ω => ∑ θ, (D.f ω).real {θ} * ∑ a, D.u a ω θ * (σ.1 (m, θ)).real {a} :=
  ⟨fun σ => payoffProfile_fin D hD σ, fun σ θ => priv_stoch D σ θ,
    fun x h0 h1 => ⟨matPriv D x h0 h1, matPriv_real D x h0 h1⟩,
    fun F hF h0 h1 => ⟨matStrat D F hF h0 h1, matStrat_real D F hF h0 h1⟩,
    fun σ m => stratProfile_fin D hD σ m⟩
