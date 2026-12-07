-- Prove2me | solution 1 for Kyprianou.Ch10.Grey.population_conditional_first_moment
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-06T13:47:09.855528+00:00
-- url     : https://prove2.me/submissions/c7e15976-6d76-4b12-a4d0-f2115983174b

import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01
import Theorems.hex_53.hex_fd.Thm_Kyprianou_Ch10_Grey_actual_population_transition_kernel
import Theorems.hex_7d.hex_87.Thm_Kyprianou_Ch10_Grey_population_markov_restricted_law
import Theorems.hex_8e.hex_83.Thm_Kyprianou_Ch10_Grey_actual_population_first_moment
import Theorems.hex_26.hex_c7.Thm_Kyprianou_Ch10_Grey_zero_initial_population_has_zero_coordinates
import Mathlib.MeasureTheory.Measure.GiryMonad

set_option autoImplicit false
open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology
open Kyprianou.Ch10
open Kyprianou.Ch10.Grey

theorem solution {Ω : Type} [MeasurableSpace Ω] (Y : CSBPRaw Ω) (T : Mechanism.Parameters)
    (hB : HasBranching Y) (hM : HasPathMarkov Y)
    (hT : HasIdentifiedMechanism Y T) (hk : T.killing = 0)
    (ρ : ℝ) (hρ : HasRightSlope (Mechanism.psi T) (ρ : EReal)) (hn : 0 ≤ ρ)
    (x s t : Time) (hx : 0 < x) (A : Set Ω) (hA : MeasurableSet[naturalPast Y s] A) :
    (∫ w in A, (Y.process (s+t) w).toReal ∂Y.law x) =
      Real.exp (-ρ*(t : ℝ)) * ∫ w in A, (Y.process s w).toReal ∂Y.law x := by
  let P := Y.law x
  let c := Real.exp (-ρ*(t : ℝ))
  let g := fun z : Mass => ENNReal.ofReal z.toReal
  have hg : Measurable g := ENNReal.continuous_ofReal.measurable.comp ENNReal.measurable_toReal
  let K := extendedTransition Y t
  have hK : Measurable K := actual_population_transition_kernel Y hB t
  have hval (z : Mass) : (∫⁻ a, g a ∂K z) = ENNReal.ofReal (c*z.toReal) := by
    by_cases hz : z = ⊤
    · simp [K,extendedTransition,hz,g,lintegral_dirac' _ hg]
    · rw [show K z = transition Y t z.toNNReal by simp [K,extendedTransition,hz],
        transition,lintegral_map hg (Y.measurable_coordinate t)]
      let i := z.toNNReal
      have hiR : (i : ℝ) = z.toReal := rfl
      by_cases hi : i = 0
      · change (∫⁻ a, g (Y.process t a) ∂Y.law i) = _
        rw [← hiR,hi,NNReal.coe_zero,mul_zero,ENNReal.ofReal_zero,← lintegral_zero (μ := Y.law 0)]
        apply lintegral_congr_ae
        filter_upwards [zero_initial_population_has_zero_coordinates Y T hT t] with w h
        simp [g,h]
      · have hip : 0 < i := pos_iff_ne_zero.mpr hi
        obtain ⟨hI,hE⟩ := actual_population_first_moment Y T hT hk ρ hρ hn i t hip
        change (∫⁻ w, ENNReal.ofReal (Y.process t w).toReal ∂Y.law i) = _
        rw [← ofReal_integral_eq_lintegral_ofReal hI (Eventually.of_forall fun _ => ENNReal.toReal_nonneg),
          hE,hiR,mul_comm]
  have hMap := population_markov_restricted_law Y hB hM x s t A hA
  have hφ : Measurable (fun z : Mass => ENNReal.ofReal (c*z.toReal)) :=
    ENNReal.continuous_ofReal.measurable.comp (ENNReal.measurable_toReal.const_mul c)
  have hEnn : (∫⁻ w in A, g (Y.process (s+t) w) ∂P) =
      ∫⁻ w in A, ENNReal.ofReal (c*(Y.process s w).toReal) ∂P := by
    rw [← lintegral_map hg (Y.measurable_coordinate _),hMap,
      Measure.lintegral_bind hK.aemeasurable hg.aemeasurable]
    simp_rw [hval]
    exact lintegral_map hφ (Y.measurable_coordinate s)
  have hIt := (actual_population_first_moment Y T hT hk ρ hρ hn x (s+t) hx).1
  have hIs := (actual_population_first_moment Y T hT hk ρ hρ hn x s hx).1
  change (∫⁻ w in A, ENNReal.ofReal (Y.process (s+t) w).toReal ∂P) = _ at hEnn
  rw [← ofReal_integral_eq_lintegral_ofReal hIt.restrict
       (Eventually.of_forall fun _ => ENNReal.toReal_nonneg),
      ← ofReal_integral_eq_lintegral_ofReal (hIs.const_mul c).restrict
       (Eventually.of_forall fun _ => mul_nonneg (Real.exp_pos _).le ENNReal.toReal_nonneg),
      integral_const_mul] at hEnn
  have h1 : 0 ≤ ∫ w in A, (Y.process (s+t) w).toReal ∂P :=
    integral_nonneg fun _ => ENNReal.toReal_nonneg
  have h2 : 0 ≤ c * ∫ w in A, (Y.process s w).toReal ∂P :=
    mul_nonneg (Real.exp_pos _).le (integral_nonneg fun _ => ENNReal.toReal_nonneg)
  exact (ENNReal.ofReal_eq_ofReal_iff h1 h2).mp hEnn
