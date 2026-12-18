-- Prove2me | solution 1 for RobustTrust.lemma_2
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T09:40:19.046519+00:00
-- url     : https://prove2.me/submissions/ce3859d9-8ebf-46f6-ade1-03e8da3436c6

import Mathlib
import Definitions.hex_c4.hex_02.Def_RobustTrust_Menus
import Theorems.hex_b5.hex_d9.Thm_exists_measurable_selection
import Theorems.hex_93.hex_ac.Thm_RobustTrust_finite_worstCase
open MeasureTheory ProbabilityTheory Set

namespace L2Conv
open RobustTrust
set_option linter.unusedSectionVars false
variable {Ω : Type} [Fintype Ω]

lemma u_integrable (D : DecisionProblem Ω) (hD : D.IsAdmissible) (ω : Ω) (θ : D.Θ)
    (ν : Measure D.A) [IsFiniteMeasure ν] : Integrable (fun a => D.u a ω θ) ν :=
  (hD.2.2.2.1 ω θ).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

lemma u_bdd (D : DecisionProblem Ω) (hD : D.IsAdmissible) (ω : Ω) (θ : D.Θ) :
    BddAbove (range fun a => |D.u a ω θ|) :=
  (isCompact_range (continuous_abs.comp (hD.2.2.2.1 ω θ))).bddAbove

lemma abs_u_le (D : DecisionProblem Ω) (hD : D.IsAdmissible) (ω : Ω) (θ : D.Θ) (a : D.A) :
    |D.u a ω θ| ≤ ⨆ a, |D.u a ω θ| := le_ciSup (u_bdd D hD ω θ) a

lemma inner_sm (D : DecisionProblem Ω) (hD : D.IsAdmissible) (ω : Ω) (κ : Kernel D.Θ D.A)
    [IsSFiniteKernel κ] :
    StronglyMeasurable (fun θ => ∫ a, D.u a ω θ ∂(κ θ)) := by
  apply StronglyMeasurable.integral_kernel_prod_right (f := fun θ a => D.u a ω θ)
  apply Measurable.stronglyMeasurable
  exact (hD.2.2.1 ω).comp measurable_swap

lemma inner_bound (D : DecisionProblem Ω) (hD : D.IsAdmissible) (ω : Ω) (ν : Measure D.A)
    [IsProbabilityMeasure ν] (θ : D.Θ) : ‖∫ a, D.u a ω θ ∂ν‖ ≤ ⨆ a, |D.u a ω θ| := by
  have := norm_integral_le_of_norm_le_const (μ := ν) (f := fun a => D.u a ω θ)
    (C := ⨆ a, |D.u a ω θ|) (Filter.Eventually.of_forall fun a => abs_u_le D hD ω θ a)
  simpa using this

lemma inner_integrable (D : DecisionProblem Ω) (hD : D.IsAdmissible) (ω : Ω) (κ : Kernel D.Θ D.A)
    [IsMarkovKernel κ] : Integrable (fun θ => ∫ a, D.u a ω θ ∂(κ θ)) (D.f ω) := by
  refine Integrable.mono' (hD.2.2.2.2 ω) (inner_sm D hD ω κ).aestronglyMeasurable ?_
  exact Filter.Eventually.of_forall fun θ => inner_bound D hD ω (κ θ) θ

/-- mixture of two Markov kernels -/
noncomputable def mixKernel {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y] (t : ℝ)
    (κ η : Kernel X Y) : Kernel X Y where
  toFun x := ENNReal.ofReal t • κ x + ENNReal.ofReal (1 - t) • η x
  measurable' := by
    refine Measure.measurable_of_measurable_coe _ fun s hs => ?_
    simp only [Measure.coe_add, Measure.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    exact ((Kernel.measurable_coe κ hs).const_mul _).add ((Kernel.measurable_coe η hs).const_mul _)

lemma mixKernel_apply {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y] (t : ℝ)
    (κ η : Kernel X Y) (x : X) :
    mixKernel t κ η x = ENNReal.ofReal t • κ x + ENNReal.ofReal (1 - t) • η x := rfl

lemma mixKernel_markov {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y] (t : ℝ)
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (κ η : Kernel X Y) [IsMarkovKernel κ] [IsMarkovKernel η] :
    IsMarkovKernel (mixKernel t κ η) := by
  constructor
  intro x
  constructor
  simp only [mixKernel_apply, Measure.coe_add, Measure.coe_smul, Pi.add_apply, Pi.smul_apply,
    measure_univ, smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_add ht0 (by linarith)]
  simp

lemma payoffProfile_mix (D : DecisionProblem Ω) (hD : D.IsAdmissible) (σ₁ σ₂ : PrivStrat D)
    (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    payoffProfile D ⟨mixKernel t σ₁.1 σ₂.1, by
      haveI := σ₁.2; haveI := σ₂.2; exact mixKernel_markov t ht0 ht1 _ _⟩ =
      t • payoffProfile D σ₁ + (1 - t) • payoffProfile D σ₂ := by
  haveI := σ₁.2; haveI := σ₂.2
  funext ω
  simp only [payoffProfile, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  have h1 : ∀ θ, ∫ a, D.u a ω θ ∂(mixKernel t σ₁.1 σ₂.1 θ) =
      t * ∫ a, D.u a ω θ ∂(σ₁.1 θ) + (1 - t) * ∫ a, D.u a ω θ ∂(σ₂.1 θ) := by
    intro θ
    rw [mixKernel_apply, integral_add_measure, integral_smul_measure, integral_smul_measure,
      ENNReal.toReal_ofReal ht0, ENNReal.toReal_ofReal (by linarith)]
    · simp [smul_eq_mul]
    · exact (u_integrable D hD ω θ (σ₁.1 θ)).smul_measure ENNReal.ofReal_ne_top
    · exact (u_integrable D hD ω θ (σ₂.1 θ)).smul_measure ENNReal.ofReal_ne_top
  simp_rw [h1]
  rw [integral_add, integral_const_mul, integral_const_mul]
  · exact (inner_integrable D hD ω σ₁.1).const_mul _
  · exact (inner_integrable D hD ω σ₂.1).const_mul _

lemma feasible_convex (D : DecisionProblem Ω) (hD : D.IsAdmissible) :
    Convex ℝ (feasibleProfiles D) := by
  rintro _ ⟨σ₁, rfl⟩ _ ⟨σ₂, rfl⟩ a b ha hb hab
  refine ⟨⟨mixKernel a σ₁.1 σ₂.1, by
      haveI := σ₁.2; haveI := σ₂.2; exact mixKernel_markov a ha (by linarith) _ _⟩, ?_⟩
  rw [payoffProfile_mix D hD σ₁ σ₂ a ha (by linarith)]
  rw [show (1 - a) = b by linarith]

end L2Conv

open Filter Topology Metric
open scoped BoundedContinuousFunction

namespace WCompact
set_option linter.unusedSectionVars false
set_option linter.deprecated false

section General
variable {Θ A : Type} [MetricSpace Θ] [CompactSpace Θ] [MeasurableSpace Θ] [BorelSpace Θ]
  [MetricSpace A] [CompactSpace A] [MeasurableSpace A] [BorelSpace A]

omit [CompactSpace Θ] [BorelSpace Θ] [MeasurableSpace A] [BorelSpace A] in
lemma meas_sup (H : Θ → A → ℝ) (hm : ∀ a, Measurable fun θ => H θ a)
    (hc : ∀ θ, Continuous (H θ)) : Measurable fun θ => ⨆ a, H θ a := by
  obtain ⟨D, hDc, hDd⟩ := TopologicalSpace.exists_countable_dense A
  have : (fun θ => ⨆ a, H θ a) = fun θ => ⨆ d : D, H θ d := by
    funext θ; exact (hDd.ciSup' (hc θ)).symm
  rw [this]
  haveI := hDc.to_subtype
  exact Measurable.iSup (fun d => hm d)

lemma meas_of_dist {X Y : Type} [MeasurableSpace X] [MetricSpace Y]
    [TopologicalSpace.SeparableSpace Y] [MeasurableSpace Y] [BorelSpace Y] (f : X → Y)
    (h : ∀ y, Measurable fun x => dist (f x) y) : Measurable f := by
  apply measurable_of_isOpen
  intro U hU
  obtain ⟨D, hDc, hDd⟩ := TopologicalSpace.exists_countable_dense Y
  set S := {p : Y × ℚ | p.1 ∈ D ∧ ball p.1 (p.2 : ℝ) ⊆ U} with hSdef
  have hS : S.Countable := by
    have : S ⊆ D ×ˢ (univ : Set ℚ) := fun p hp => ⟨hp.1, mem_univ _⟩
    exact (hDc.prod (Set.countable_univ)).mono this
  have heq : f ⁻¹' U = ⋃ p ∈ S, {x | dist (f x) p.1 < (p.2 : ℝ)} := by
    ext x; constructor
    · intro hx
      obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hU (f x) hx
      obtain ⟨y, hyD, hy⟩ := hDd.exists_dist_lt (f x) (by positivity : 0 < ε / 3)
      obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show ε / 3 < 2 * ε / 3 by linarith)
      refine mem_iUnion₂.2 ⟨(y, q), ⟨hyD, fun z hz => hball ?_⟩, ?_⟩
      · rw [mem_ball] at hz ⊢
        have := dist_triangle z y (f x)
        rw [dist_comm y (f x)] at this
        simp only at hz
        linarith
      · show dist (f x) y < (q : ℝ)
        linarith
    · intro hx
      obtain ⟨p, hp, hxp⟩ := mem_iUnion₂.1 hx
      exact hp.2 (by rw [mem_ball]; exact hxp)
  rw [heq]
  exact MeasurableSet.biUnion hS (fun p _ => measurableSet_lt (h p.1) measurable_const)

omit [CompactSpace Θ] [BorelSpace Θ] [MeasurableSpace A] [BorelSpace A] in
lemma meas_curry (F : Θ → A → ℝ) (hm : ∀ a, Measurable fun θ => F θ a)
    (hc : ∀ θ, Continuous (F θ)) :
    @Measurable _ _ _ (borel C(A, ℝ)) (fun θ => (⟨F θ, hc θ⟩ : C(A, ℝ))) := by
  letI : MeasurableSpace C(A, ℝ) := borel _
  haveI : BorelSpace C(A, ℝ) := ⟨rfl⟩
  refine meas_of_dist _ (fun y => ?_)
  have : (fun θ => dist (⟨F θ, hc θ⟩ : C(A, ℝ)) y) = fun θ => ⨆ a, dist (F θ a) (y a) :=
    funext fun θ => ContinuousMap.dist_eq_iSup
  rw [this]
  exact meas_sup (fun θ a => dist (F θ a) (y a)) (fun a => (hm a).dist measurable_const)
    (fun θ => (hc θ).dist y.continuous)

omit [MeasurableSpace A] [BorelSpace A] in
/-- uniform-in-the-action `L¹` approximation of a Carathéodory integrand by continuous ones -/
lemma approx_cara (ρ : Measure Θ) [IsFiniteMeasure ρ] (F : Θ → A → ℝ)
    (hm : ∀ a, Measurable fun θ => F θ a) (hc : ∀ θ, Continuous (F θ))
    (hE : Integrable (fun θ => ⨆ a, |F θ a|) ρ) (ε : ℝ) (hε : 0 < ε) :
    ∃ G : Θ × A → ℝ, Continuous G ∧ (∃ K, ∀ p, |G p| ≤ K) ∧
      (∀ θ, BddAbove (range fun a => |F θ a - G (θ, a)|)) ∧
      ∫ θ, ⨆ a, |F θ a - G (θ, a)| ∂ρ ≤ ε := by
  letI : MeasurableSpace C(A, ℝ) := borel _
  haveI : BorelSpace C(A, ℝ) := ⟨rfl⟩
  set Φ : Θ → C(A, ℝ) := fun θ => ⟨F θ, hc θ⟩ with hΦ
  have hΦm : Measurable Φ := meas_curry F hm hc
  have hnorm : ∀ θ, ‖Φ θ‖ = ⨆ a, |F θ a| := fun θ => by
    rw [ContinuousMap.norm_eq_iSup_norm]; rfl
  have hΦi : Integrable Φ ρ := by
    refine ⟨hΦm.aestronglyMeasurable, ?_⟩
    have : HasFiniteIntegral (fun θ => ⨆ a, |F θ a|) ρ := hE.2
    refine this.congr' (Filter.Eventually.of_forall fun θ => ?_)
    rw [hnorm θ, Real.norm_eq_abs, abs_of_nonneg (Real.iSup_nonneg fun a => abs_nonneg _)]
  obtain ⟨g, hg, -⟩ := hΦi.exists_boundedContinuous_integral_sub_le hε
  have hdiff : ∀ θ, ‖Φ θ - g θ‖ = ⨆ a, |F θ a - g θ a| := fun θ => by
    rw [ContinuousMap.norm_eq_iSup_norm]; rfl
  refine ⟨fun p => g p.1 p.2, ?_, ⟨‖g‖, fun p => ?_⟩, fun θ => ?_, ?_⟩
  · exact continuous_eval.comp ((g.continuous.comp continuous_fst).prodMk
      continuous_snd)
  · calc |g p.1 p.2| = ‖g p.1 p.2‖ := (Real.norm_eq_abs _).symm
      _ ≤ ‖g p.1‖ := (g p.1).norm_coe_le_norm p.2
      _ ≤ ‖g‖ := g.norm_coe_le_norm p.1
  · exact (isCompact_range ((hc θ).sub (g θ).continuous).abs).bddAbove
  · simp only [← hdiff]; exact hg

omit [CompactSpace Θ] [BorelSpace Θ] [BorelSpace A] in
lemma int_of_fst (ρ : Measure Θ) (F : Θ → A → ℝ)
    (hF : Measurable fun p : Θ × A => F p.1 p.2) (hc : ∀ θ, Continuous (F θ))
    (hE : Integrable (fun θ => ⨆ a, |F θ a|) ρ) (π : Measure (Θ × A))
    (hπ : π.map Prod.fst = ρ) : Integrable (fun p : Θ × A => F p.1 p.2) π := by
  have hEi : Integrable (fun p : Θ × A => ⨆ a, |F p.1 a|) π := by
    rw [← hπ] at hE
    exact hE.comp_measurable measurable_fst
  refine hEi.mono' hF.aestronglyMeasurable (Filter.Eventually.of_forall fun p => ?_)
  rw [Real.norm_eq_abs]
  exact le_ciSup (isCompact_range (hc p.1).abs).bddAbove p.2

omit [MeasurableSpace A] [BorelSpace A] in
lemma meas_env (F : Θ → A → ℝ) (hm : ∀ a, Measurable fun θ => F θ a)
    (hc : ∀ θ, Continuous (F θ)) : Measurable fun θ => ⨆ a, |F θ a| :=
  meas_sup (fun θ a => |F θ a|) (fun a => (hm a).abs) (fun θ => (hc θ).abs)

lemma cont_int (ρ : Measure Θ) [IsProbabilityMeasure ρ] (F : Θ → A → ℝ)
    (hF : Measurable fun p : Θ × A => F p.1 p.2) (hc : ∀ θ, Continuous (F θ))
    (hE : Integrable (fun θ => ⨆ a, |F θ a|) ρ) :
    ContinuousOn (fun π : ProbabilityMeasure (Θ × A) => ∫ p, F p.1 p.2 ∂(π : Measure (Θ × A)))
      {π | (π : Measure (Θ × A)).map Prod.fst = ρ} := by
  have hm : ∀ a, Measurable fun θ => F θ a := fun a => hF.comp (measurable_id.prodMk measurable_const)
  apply continuousOn_of_uniform_approx_of_continuousOn
  intro u hu
  obtain ⟨ε, hε, hεu⟩ := Metric.mem_uniformity_dist.1 hu
  obtain ⟨G, hGc, ⟨K, hK⟩, hbdd, hint⟩ := approx_cara ρ F hm hc hE (ε / 2) (by positivity)
  set g : Θ × A →ᵇ ℝ := BoundedContinuousFunction.mkOfCompact ⟨G, hGc⟩ with hg
  refine ⟨fun π => ∫ p, g p ∂(π : Measure (Θ × A)), ?_, fun π hπ => hεu ?_⟩
  · exact (continuous_iff_continuousAt.2 fun π =>
      ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.1 (tendsto_id (x := 𝓝 π)) g).continuousOn
  · simp only [mem_setOf_eq] at hπ
    set h : Θ → ℝ := fun θ => ⨆ a, |F θ a - G (θ, a)| with hh
    have hGm : Measurable G := hGc.measurable
    have hhm : Measurable h := meas_sup (fun θ a => |F θ a - G (θ, a)|)
      (fun a => ((hm a).sub (hGm.comp (measurable_id.prodMk measurable_const))).abs)
      (fun θ => ((hc θ).sub (hGc.comp (continuous_const.prodMk continuous_id))).abs)
    have hEm : Measurable fun θ => ⨆ a, |F θ a| := meas_env F hm hc
    have hEi : Integrable (fun p : Θ × A => ⨆ a, |F p.1 a|) (π : Measure (Θ × A)) := by
      rw [← hπ] at hE
      exact hE.comp_measurable measurable_fst
    have hFi : Integrable (fun p : Θ × A => F p.1 p.2) (π : Measure (Θ × A)) := by
      refine hEi.mono' hF.aestronglyMeasurable (Filter.Eventually.of_forall fun p => ?_)
      rw [Real.norm_eq_abs]
      exact le_ciSup (isCompact_range (hc p.1).abs).bddAbove p.2
    have hgi : Integrable (fun p => g p) (π : Measure (Θ × A)) := g.integrable _
    have hhi : Integrable (fun p : Θ × A => h p.1) (π : Measure (Θ × A)) := by
      have : Integrable h ρ := by
        refine (hE.add (integrable_const |K|)).mono' hhm.aestronglyMeasurable
          (Filter.Eventually.of_forall fun θ => ?_)
        rw [Real.norm_eq_abs, abs_of_nonneg (Real.iSup_nonneg fun a => abs_nonneg _)]
        refine Real.iSup_le (fun a => ?_) (add_nonneg (Real.iSup_nonneg fun a => abs_nonneg _) (abs_nonneg K))
        have h1 : |F θ a| ≤ ⨆ a, |F θ a| := le_ciSup (isCompact_range (hc θ).abs).bddAbove a
        have h2 : |G (θ, a)| ≤ |K| := (hK _).trans (le_abs_self K)
        calc |F θ a - G (θ, a)| ≤ |F θ a| + |G (θ, a)| := abs_sub _ _
          _ ≤ _ := add_le_add h1 h2
      rw [← hπ] at this
      exact this.comp_measurable measurable_fst
    have hpt : ∀ p : Θ × A, |F p.1 p.2 - g p| ≤ h p.1 := fun p =>
      le_ciSup (hbdd p.1) p.2
    rw [dist_eq_norm, Real.norm_eq_abs, ← integral_sub hFi hgi]
    calc |∫ p, F p.1 p.2 - g p ∂(π : Measure (Θ × A))|
        ≤ ∫ p, |F p.1 p.2 - g p| ∂(π : Measure (Θ × A)) := abs_integral_le_integral_abs
      _ ≤ ∫ p, h p.1 ∂(π : Measure (Θ × A)) :=
          integral_mono (hFi.sub hgi).abs hhi hpt
      _ = ∫ θ, h θ ∂ρ := by
          rw [← hπ, integral_map measurable_fst.aemeasurable hhm.aestronglyMeasurable]
      _ ≤ ε / 2 := hint
      _ < ε := by linarith

end General

section Giry
open scoped ENNReal NNReal

lemma giry_meas {X : Type} [MetricSpace X] [MeasurableSpace X] [BorelSpace X] :
    @Measurable (ProbabilityMeasure X) (Measure X) (borel _) _
      (fun π => (π : Measure X)) := by
  letI : MeasurableSpace (ProbabilityMeasure X) := borel _
  haveI : BorelSpace (ProbabilityMeasure X) := ⟨rfl⟩
  haveI : ∀ π : ProbabilityMeasure X, IsProbabilityMeasure (π : Measure X) := fun π => π.2
  refine Measurable.measure_of_isPiSystem_of_isProbabilityMeasure
    (BorelSpace.measurable_eq.trans (borel_eq_generateFrom_isClosed)) isPiSystem_isClosed ?_
  intro F hF
  have hδ : ∀ n : ℕ, (0 : ℝ) < 1 / ((n : ℝ) + 1) := fun n => by positivity
  have hlim : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  refine ENNReal.measurable_of_tendsto (f := fun n (π : ProbabilityMeasure X) =>
    ∫⁻ x, (thickenedIndicator (hδ n) F x : ℝ≥0∞) ∂(π : Measure X)) (fun n => ?_) ?_
  · exact (ProbabilityMeasure.continuous_lintegral_boundedContinuousFunction
      (thickenedIndicator (hδ n) F)).measurable
  · rw [tendsto_pi_nhds]
    intro π
    exact tendsto_lintegral_thickenedIndicator_of_isClosed (π : Measure X) hF hδ hlim

end Giry

section Model
open RobustTrust ProbabilityTheory
variable {Ω : Type} [Fintype Ω]

noncomputable def ρh (D : DecisionProblem Ω) : Measure D.Θ :=
  ((Fintype.card Ω : ENNReal)⁻¹) • ∑ ω, D.f ω

lemma ρh_prob (D : DecisionProblem Ω) (hD : D.IsAdmissible) [Nonempty Ω] :
    IsProbabilityMeasure (ρh D) := by
  constructor
  have hc : (Fintype.card Ω : ENNReal) ≠ 0 := by simp
  simp only [ρh, Measure.smul_apply, Measure.coe_finset_sum, Finset.sum_apply, smul_eq_mul]
  have : ∀ ω, D.f ω univ = 1 := fun ω => (hD.2.1 ω).measure_univ
  simp only [this, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
  exact ENNReal.inv_mul_cancel hc (by simp)

lemma ac_ρh (D : DecisionProblem Ω) [Nonempty Ω] (ω : Ω) : D.f ω ≪ ρh D := by
  intro s hs
  simp only [ρh, Measure.smul_apply, Measure.coe_finset_sum, Finset.sum_apply, smul_eq_mul] at hs
  have hc : (Fintype.card Ω : ENNReal)⁻¹ ≠ 0 := by simp
  rcases mul_eq_zero.1 hs with h | h
  · exact absurd h hc
  · exact (Finset.sum_eq_zero_iff.1 h) ω (Finset.mem_univ _)

noncomputable def hd (D : DecisionProblem Ω) (ω : Ω) (θ : D.Θ) : ℝ :=
  ((D.f ω).rnDeriv (ρh D) θ).toReal

noncomputable def Fw (D : DecisionProblem Ω) (ω : Ω) (θ : D.Θ) (a : D.A) : ℝ :=
  hd D ω θ * D.u a ω θ

variable (D : DecisionProblem Ω) (hD : D.IsAdmissible)
include hD

lemma Fw_meas (ω : Ω) : Measurable fun p : D.Θ × D.A => Fw D ω p.1 p.2 :=
  ((Measure.measurable_rnDeriv _ _).ennreal_toReal.comp measurable_fst).mul
    ((hD.2.2.1 ω).comp measurable_swap)

lemma Fw_cont (ω : Ω) (θ : D.Θ) : Continuous (Fw D ω θ) :=
  continuous_const.mul (hD.2.2.2.1 ω θ)

lemma Fw_env [Nonempty Ω] (ω : Ω) : Integrable (fun θ => ⨆ a, |Fw D ω θ a|) (ρh D) := by
  have : (fun θ => ⨆ a, |Fw D ω θ a|) = fun θ => ((D.f ω).rnDeriv (ρh D) θ).toReal •
      ⨆ a, |D.u a ω θ| := by
    funext θ
    simp only [Fw, hd, abs_mul, ENNReal.abs_toReal, smul_eq_mul]
    exact (Real.mul_iSup_of_nonneg ENNReal.toReal_nonneg _).symm
  rw [this]
  haveI := hD.2.1 ω
  haveI := ρh_prob D hD
  exact (integrable_rnDeriv_smul_iff (ac_ρh D ω)).2 (hD.2.2.2.2 ω)

lemma Fw_comp [Nonempty Ω] (ω : Ω) (κ : Kernel D.Θ D.A) [IsMarkovKernel κ] :
    ∫ p, Fw D ω p.1 p.2 ∂(ρh D ⊗ₘ κ) = ∫ θ, ∫ a, D.u a ω θ ∂(κ θ) ∂(D.f ω) := by
  haveI := ρh_prob D hD
  haveI := hD.2.1 ω
  have hfst : (ρh D ⊗ₘ κ).map Prod.fst = ρh D := Measure.fst_compProd _ _
  rw [Measure.integral_compProd (int_of_fst (ρh D) (Fw D ω) (Fw_meas D hD ω) (Fw_cont D hD ω)
    (Fw_env D hD ω) _ hfst)]
  simp only [Fw, integral_const_mul]
  have := integral_rnDeriv_smul (μ := D.f ω) (ν := ρh D)
    (f := fun θ => ∫ a, D.u a ω θ ∂(κ θ)) (ac_ρh D ω)
  simpa [hd, smul_eq_mul] using this

omit hD in
noncomputable def Φ (π : ProbabilityMeasure (D.Θ × D.A)) : Ω → ℝ :=
  fun ω => ∫ p, Fw D ω p.1 p.2 ∂(π : Measure (D.Θ × D.A))

omit hD in
def R : Set (ProbabilityMeasure (D.Θ × D.A)) :=
  {π | (π : Measure (D.Θ × D.A)).map Prod.fst = ρh D}

lemma feas_eq [Nonempty Ω] : feasibleProfiles D = Φ D '' R D := by
  haveI := ρh_prob D hD
  haveI : Nonempty D.A := hD.1
  ext w; constructor
  · rintro ⟨σ, rfl⟩
    haveI := σ.2
    refine ⟨⟨ρh D ⊗ₘ σ.1, inferInstance⟩, Measure.fst_compProd _ _, ?_⟩
    funext ω
    exact Fw_comp D hD ω σ.1
  · rintro ⟨π, hπ, rfl⟩
    set κ := (π : Measure (D.Θ × D.A)).condKernel
    have hdis : (π : Measure (D.Θ × D.A)).fst ⊗ₘ κ = π := Measure.disintegrate _ _
    have hfst : (π : Measure (D.Θ × D.A)).fst = ρh D := hπ
    refine ⟨⟨κ, inferInstance⟩, ?_⟩
    funext ω
    show ∫ θ, ∫ a, D.u a ω θ ∂(κ θ) ∂(D.f ω) = ∫ p, Fw D ω p.1 p.2 ∂(π : Measure (D.Θ × D.A))
    rw [← Fw_comp D hD ω κ]
    conv_rhs => rw [← hdis, hfst]

lemma R_compact [Nonempty Ω] : IsCompact (R D) := by
  haveI := ρh_prob D hD
  set ρ' : ProbabilityMeasure D.Θ := ⟨ρh D, inferInstance⟩
  have : R D = {π : ProbabilityMeasure (D.Θ × D.A) |
      π.map (continuous_fst.measurable.aemeasurable) = ρ'} := by
    ext π
    simp only [R, mem_setOf_eq]
    rw [← ProbabilityMeasure.toMeasure_injective.eq_iff, ProbabilityMeasure.toMeasure_map]
    rfl
  rw [this]
  exact (isClosed_eq (ProbabilityMeasure.continuous_map continuous_fst) continuous_const).isCompact

lemma Φ_cont [Nonempty Ω] : ContinuousOn (Φ D) (R D) := by
  haveI := ρh_prob D hD
  exact continuousOn_pi.2 fun ω => cont_int (ρh D) (Fw D ω) (Fw_meas D hD ω)
    (Fw_cont D hD ω) (Fw_env D hD ω)

theorem W_compact : IsCompact (feasibleProfiles D) := by
  rcases isEmpty_or_nonempty Ω with hΩ | hΩ
  · exact Set.Subsingleton.isCompact (fun x _ y _ => Subsingleton.elim x y)
  · rw [feas_eq D hD]
    exact (R_compact D hD).image_of_continuousOn (Φ_cont D hD)

omit hD in
lemma Φ_image_meas [Nonempty Ω] (hD : D.IsAdmissible)
    (U : Set (ProbabilityMeasure (D.Θ × D.A))) (hU : IsOpen U) :
    MeasurableSet (Φ D '' (R D ∩ U)) := by
  letI : MetricSpace (ProbabilityMeasure (D.Θ × D.A)) :=
    TopologicalSpace.metrizableSpaceMetric _
  obtain ⟨F, hFc, -, hFU, -⟩ := hU.exists_iUnion_isClosed
  rw [← hFU, inter_iUnion, image_iUnion]
  refine MeasurableSet.iUnion fun n => ?_
  have hK : IsCompact (R D ∩ F n) := (R_compact D hD).inter_right (hFc n)
  exact ((hK.image_of_continuousOn ((Φ_cont D hD).mono inter_subset_left)).isClosed).measurableSet

theorem realize (g : Belief Ω → Ω → ℝ) (hg : IsProfileMap D g) :
    ∃ σ : AgentStrat D, ∀ m, stratProfile D σ m = g m := by
  haveI : Nonempty D.A := hD.1
  rcases isEmpty_or_nonempty Ω with hΩ | hΩ
  · refine ⟨⟨Kernel.const _ (Measure.dirac (Classical.arbitrary D.A)), inferInstance⟩,
      fun m => Subsingleton.elim _ _⟩
  haveI := ρh_prob D hD
  set Y := ProbabilityMeasure (D.Θ × D.A)
  letI : MetricSpace Y := TopologicalSpace.metrizableSpaceMetric Y
  haveI : TopologicalSpace.SeparableSpace Y :=
    TopologicalSpace.isSeparable_univ_iff.1 isCompact_univ.isSeparable
  set Ψ : Belief Ω → Set Y := fun m => R D ∩ Φ D ⁻¹' {g m} with hΨ
  have hne : ∀ m, (Ψ m).Nonempty := fun m => by
    have := hg.2 m
    rw [feas_eq D hD] at this
    obtain ⟨π, hπ, he⟩ := this
    exact ⟨π, hπ, he⟩
  have hRc : IsClosed (R D) := (R_compact D hD).isClosed
  have hcl : ∀ m, IsClosed (Ψ m) := fun m =>
    (Φ_cont D hD).preimage_isClosed_of_isClosed hRc isClosed_singleton
  have hmeas : ∀ U : Set Y, IsOpen U → MeasurableSet {m | (Ψ m ∩ U).Nonempty} := by
    intro U hU
    have : {m | (Ψ m ∩ U).Nonempty} = g ⁻¹' (Φ D '' (R D ∩ U)) := by
      ext m; simp only [mem_setOf_eq, mem_preimage, mem_image, hΨ]
      constructor
      · rintro ⟨π, ⟨hπR, hπe⟩, hπU⟩; exact ⟨π, ⟨hπR, hπU⟩, hπe⟩
      · rintro ⟨π, ⟨hπR, hπU⟩, hπe⟩; exact ⟨π, ⟨hπR, hπe⟩, hπU⟩
    rw [this]
    exact hg.1 (Φ_image_meas D hD U hU)
  obtain ⟨P, hPm, hP⟩ : ∃ P : Belief Ω → Y, @Measurable _ _ _ (borel Y) P ∧ ∀ m, P m ∈ Ψ m := by
    letI : MeasurableSpace Y := borel Y
    haveI : BorelSpace Y := ⟨rfl⟩
    exact exists_measurable_selection hne hcl hmeas
  have hκm : Measurable fun m => ((P m : Y) : Measure (D.Θ × D.A)) := giry_meas.comp hPm
  set κ : Kernel (Belief Ω) (D.Θ × D.A) := ⟨fun m => (P m : Measure (D.Θ × D.A)), hκm⟩ with hκ
  haveI : IsMarkovKernel κ := ⟨fun m => (P m).2⟩
  set σk := κ.condKernel
  have hdis : κ.fst ⊗ₖ σk = κ := Kernel.disintegrate _ _
  have hfst : ∀ m, κ.fst m = ρh D := fun m => by
    rw [Kernel.fst_apply]; exact (hP m).1
  set σa : AgentStrat D := ⟨σk, inferInstance⟩ with hσa
  refine ⟨σa, fun m => ?_⟩
  funext ω
  have hm : (P m : Measure (D.Θ × D.A)) = ρh D ⊗ₘ (privAt D σa m).1 := by
    have := congrArg (fun k => k m) hdis
    rw [Kernel.compProd_apply_eq_compProd_sectR, hfst] at this
    exact this.symm
  have := (privAt D σa m).2
  have h2 := Fw_comp D hD ω (privAt D σa m).1
  rw [← hm] at h2
  have h3 : Φ D (P m) ω = g m ω := by rw [(hP m).2]
  rw [← h3]
  exact h2.symm

end Model

end WCompact

open RobustTrust in
theorem solution {Ω : Type} [Fintype Ω] (D : DecisionProblem Ω) (hD : D.IsAdmissible) :
    IsCompact (feasibleProfiles D) ∧ Convex ℝ (feasibleProfiles D) ∧
      (∀ σ : AgentStrat D, IsProfileMap D (stratProfile D σ)) ∧
      ∀ g : Belief Ω → Ω → ℝ, IsProfileMap D g →
        ∃ σ : AgentStrat D, ∀ m, stratProfile D σ m = g m :=
  ⟨WCompact.W_compact D hD, L2Conv.feasible_convex D hD,
    fun σ => ⟨(RobustTrust.finite_worstCase D hD).1 σ, fun m => ⟨privAt D σ m, rfl⟩⟩,
    fun g hg => WCompact.realize D hD g hg⟩
