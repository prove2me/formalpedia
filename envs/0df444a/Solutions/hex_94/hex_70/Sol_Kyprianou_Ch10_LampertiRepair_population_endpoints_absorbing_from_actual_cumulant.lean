-- Prove2me | solution 1 for Kyprianou.Ch10.LampertiRepair.population_endpoints_absorbing_from_actual_cumulant
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-07T10:43:00.66119+00:00
-- url     : https://prove2.me/submissions/fa244a06-04d2-46fa-a5e5-12b118643723

import Definitions.hex_30.hex_bb.Def_Kyprianou_Ch10_Core04
import Theorems.hex_e0.hex_57.Thm_Kyprianou_Ch10_Grey_positive_laplace_kernel_continuous
import Mathlib.MeasureTheory.Integral.Lebesgue.Sub
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Theorems.hex_0c.hex_fe.Thm_Kyprianou_Ch10_LampertiRepair_population_absorbs_of_uniform_markov_terminal_rewards

open MeasureTheory Set Filter Kyprianou.Ch10
open scoped ENNReal NNReal Topology
set_option autoImplicit false

private theorem extended_transition_evaluates_laplace {Ω : Type} [MeasurableSpace Ω]
    (Y : CSBPRaw Ω) (T : Mechanism.Parameters) (u : ℝ → Time → ℝ)
    (hu : ∀ x t θ : Time, laplace Y x t θ =
       expNegMass (Real.toNNReal (u (t : ℝ) θ)) (x : Mass))
    (t θ : Time) (a : Mass) :
    (∫⁻ z, expNegMass θ z ∂extendedTransition Y t a) =
      expNegMass (Real.toNNReal (u (t : ℝ) θ)) a := by
  have hG : Measurable (expNegMass θ) := by
    unfold expNegMass
    exact Measurable.ite (measurableSet_singleton ⊤) measurable_const (by fun_prop)
  by_cases ha : a = ⊤
  · subst a
    rw [extendedTransition_top,lintegral_dirac' _ hG]
    simp [expNegMass]
  · lift a to ℝ≥0 using ha with r
    rw [extendedTransition_finite]
    unfold transition
    rw [lintegral_map hG (Y.measurable_coordinate t)]
    exact hu r t θ

private theorem nonzero_signal_controls_boundary_weight
    (g b : Mass → Mass) (hg : Continuous g) (hb : Continuous b)
    (h0 : ∀ a, g a = 0 → b a = 0) (δ : Mass) (hδ : 0 < δ) :
    ∃ ε : Mass, 0 < ε ∧ ∀ a, g a < ε → b a ≤ δ := by
  let S := {a | δ ≤ b a}
  have hS : IsCompact S := (isClosed_le continuous_const hb).isCompact
  by_cases hn : S.Nonempty
  · obtain ⟨a,ha,hmin⟩ := hS.exists_isMinOn hn hg.continuousOn
    have ha' : g a ≠ 0 := by
      intro h
      exact hδ.not_ge ((show δ ≤ b a from ha).trans_eq (h0 a h))
    refine ⟨g a,pos_iff_ne_zero.mpr ha',fun z hz => le_of_lt ?_⟩
    exact lt_of_not_ge (fun h => hz.not_ge (hmin (show z ∈ S from h)))
  · refine ⟨1,zero_lt_one,fun z _ => le_of_lt (lt_of_not_ge ?_)⟩
    intro h
    exact hn ⟨z,h⟩

private theorem expNegMass_antitone_parameter (q r : Time) (h : q ≤ r) (a : Mass) :
    expNegMass r a ≤ expNegMass q a := by
  by_cases ha : a = ⊤
  · simp [expNegMass,ha]
  simp only [expNegMass,ha,if_false]
  exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr
    (neg_le_neg (mul_le_mul_of_nonneg_right (by exact_mod_cast h) ENNReal.toReal_nonneg)))

private theorem expNegMass_le_one' (q : Time) (a : Mass) : expNegMass q a ≤ 1 := by
  refine (expNegMass_antitone_parameter 0 q zero_le a).trans ?_
  by_cases ha : a = ⊤ <;> simp [expNegMass,ha]

private theorem expNegMass_zero_iff' (q : Time) (a : Mass) : expNegMass q a = 0 ↔ a = ⊤ := by
  by_cases ha : a = ⊤ <;> simp [expNegMass,ha,Real.exp_pos]

private theorem expNegMass_complement_zero_iff' (q : Time) (hq : 0 < q) (a : Mass) :
    1 - expNegMass q a = 0 ↔ a = 0 := by
  by_cases ha : a = ⊤
  · simp [expNegMass,ha]
  by_cases h0 : a = 0
  · simp [h0,expNegMass]
  have hlt : expNegMass q a < 1 := by
    simp only [expNegMass,ha,if_false]
    exact ENNReal.ofReal_lt_one.mpr (Real.exp_lt_one_iff.mpr (neg_neg_of_pos
      (mul_pos (by exact_mod_cast hq) (ENNReal.toReal_pos h0 ha))))
  exact iff_of_false (ne_of_gt (tsub_pos_of_lt hlt)) h0

private theorem extended_transition_evaluates_laplace_complement {Ω : Type} [MeasurableSpace Ω]
    (Y : CSBPRaw Ω) (T : Mechanism.Parameters) (u : ℝ → Time → ℝ)
    (hu : ∀ x t θ : Time, laplace Y x t θ =
       expNegMass (Real.toNNReal (u (t : ℝ) θ)) (x : Mass))
    (t θ : Time) (a : Mass) (hθ : 0 < θ) :
    (∫⁻ z, 1 - expNegMass θ z ∂extendedTransition Y t a) =
      1 - expNegMass (Real.toNNReal (u (t : ℝ) θ)) a := by
  let P := extendedTransition Y t a
  letI : IsProbabilityMeasure P := by
    by_cases ha : a = ⊤
    · simp [P,ha,extendedTransition_top]; infer_instance
    · haveI := Y.probability a.toNNReal
      unfold P extendedTransition
      rw [if_neg ha]
      exact Measure.isProbabilityMeasure_map (Y.measurable_coordinate t).aemeasurable
  have he := extended_transition_evaluates_laplace Y T u hu t θ a
  have hfin : ∫⁻ z, expNegMass θ z ∂P ≠ ⊤ := by
    change (∫⁻ z, expNegMass θ z ∂extendedTransition Y t a) ≠ ⊤
    rw [he]
    exact ne_top_of_le_ne_top ENNReal.one_ne_top (expNegMass_le_one' _ _)
  rw [lintegral_sub (μ := P) (f := fun _ => 1)
    (Kyprianou.Ch10.Grey.positive_laplace_kernel_continuous θ hθ).1.measurable hfin
    (Eventually.of_forall (expNegMass_le_one' θ))]
  simp only [lintegral_const, measure_univ, mul_one]
  rw [he]

theorem solution {Ω : Type} [MeasurableSpace Ω]
    (Y : CSBPRaw Ω) (hY : HasBranching Y) (hM : HasPathMarkov Y)
    (hC : StageDPathwise.HasAlmostSureCadlag Y) (T : Mechanism.Parameters)
    (u : ℝ → Time → ℝ) (hu : Mechanism.HasCumulantODE u T)
    (hLap : ∀ x t θ : Time, laplace Y x t θ =
      expNegMass (Real.toNNReal (u (t : ℝ) θ)) (x : Mass))
    (hPos : ∀ s ≥ 0, 0 < u s 1)
    (x : Time) (infinity : Bool) :
    let a : Mass := if infinity then ⊤ else 0
    ∀ᵐ w ∂Y.law x, ∀ s t : Time, s ≤ t → Y.process s w = a → Y.process t w = a := by
  classical
  let a : Mass := if infinity then ⊤ else 0
  let F (c : Time) (z : Mass) := if infinity then expNegMass c z else 1 - expNegMass c z
  have hF (c : Time) (hc : 0 < c) : Continuous (F c) := by
    have H := (Kyprianou.Ch10.Grey.positive_laplace_kernel_continuous c hc).1
    cases infinity
    · exact (ENNReal.continuous_sub_left ENNReal.one_ne_top).comp H
    · exact H
  have hZero (c : Time) (hc : 0 < c) (z : Mass) : F c z = 0 ↔ z = a := by
    cases infinity
    · exact expNegMass_complement_zero_iff' c hc z
    · exact expNegMass_zero_iff' c z
  have hR (t : Time) (z : Mass) :
      (∫⁻ v, F 1 v ∂extendedTransition Y t z) = F (Real.toNNReal (u (t : ℝ) 1)) z := by
    cases infinity
    · exact extended_transition_evaluates_laplace_complement Y T u hLap t 1 z zero_lt_one
    · exact extended_transition_evaluates_laplace Y T u hLap t 1 z
  have hExt (t : Time) : ∃ c : Time, 0 < c ∧
      ∀ s : Time, s ≤ t → ∀ z, F (Real.toNNReal (u (s : ℝ) 1)) z ≤ F c z := by
    have H : ContinuousOn (fun s : ℝ => u s 1) (Icc 0 (t : ℝ)) :=
      fun s hs => (hu.2 s hs.1 1).2.continuousWithinAt.mono Icc_subset_Ici_self
    have hn : (Icc (0:ℝ) (t:ℝ)).Nonempty := ⟨0,le_rfl,t.coe_nonneg⟩
    cases infinity
    · obtain ⟨r,hr,hmax⟩ := isCompact_Icc.exists_isMaxOn hn H
      refine ⟨Real.toNNReal (u r 1), Real.toNNReal_pos.mpr (hPos r hr.1), ?_⟩
      intro s hs z
      exact tsub_le_tsub_left (expNegMass_antitone_parameter _ _
        (Real.toNNReal_mono (hmax ⟨s.coe_nonneg, NNReal.coe_le_coe.mpr hs⟩)) z) 1
    · obtain ⟨r,hr,hmin⟩ := isCompact_Icc.exists_isMinOn hn H
      refine ⟨Real.toNNReal (u r 1), Real.toNNReal_pos.mpr (hPos r hr.1), ?_⟩
      intro s hs z
      exact expNegMass_antitone_parameter _ _
        (Real.toNNReal_mono (hmin ⟨s.coe_nonneg, NNReal.coe_le_coe.mpr hs⟩)) z
  let K (n : ℕ) : Mass := ENNReal.ofReal (1 / ((n : ℝ)+1))
  have hK (n : ℕ) : 0 < K n := ENNReal.ofReal_pos.mpr (by positivity)
  have hLim : Tendsto K atTop (𝓝 0) := by
    have H : Tendsto (fun n : ℕ => 1 / ((n : ℝ)+1)) atTop (𝓝 (0 : ℝ)) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    have H' : Tendsto ENNReal.ofReal (𝓝 (0 : ℝ)) (𝓝 (0 : Mass)) := by
      simpa only [ENNReal.ofReal_zero] using ENNReal.continuous_ofReal.continuousAt (x := (0 : ℝ)).tendsto
    exact H'.comp H
  have hE (q : ℚ) (n : ℕ) : ∃ ε : Mass, 0 < ε ∧
      ∀ s : Time, s < Real.toNNReal (q : ℝ) → ∀ z, F 1 z < ε →
        (∫⁻ v, F 1 v ∂extendedTransition Y ((Real.toNNReal (q : ℝ))-s) z) ≤ K n := by
    let t := Real.toNNReal (q : ℝ)
    obtain ⟨c,hc,h⟩ := hExt t
    obtain ⟨ε,hε,hb⟩ := nonzero_signal_controls_boundary_weight
      (F 1) (F c) (hF 1 zero_lt_one) (hF c hc)
      (fun z hz => (hZero c hc z).2 ((hZero 1 zero_lt_one z).1 hz)) (K n) (hK n)
    refine ⟨ε,hε,?_⟩
    intro s _ z hz
    change (∫⁻ v, F 1 v ∂extendedTransition Y (t-s) z) ≤ K n
    rw [hR]
    exact (h (t-s) tsub_le_self z).trans (hb z hz)
  choose ε hε hbound using hE
  have h := Kyprianou.Ch10.LampertiRepair.population_absorbs_of_uniform_markov_terminal_rewards Y hY hM hC x
    (F 1) (F 1) (hF 1 zero_lt_one).measurable (hF 1 zero_lt_one)
    (fun _ hz => hz) ε (fun _ => K) hε (fun _ => hLim) hbound
  filter_upwards [h] with w hw
  intro s t hst hs
  exact (hZero 1 zero_lt_one _).1 (hw s t hst ((hZero 1 zero_lt_one _).2 hs))
