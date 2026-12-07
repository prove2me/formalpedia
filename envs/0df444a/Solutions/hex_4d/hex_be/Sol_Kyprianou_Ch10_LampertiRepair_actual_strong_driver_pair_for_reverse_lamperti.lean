-- Prove2me | solution 1 for Kyprianou.Ch10.LampertiRepair.actual_strong_driver_pair_for_reverse_lamperti
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-07T17:21:03.661893+00:00
-- url     : https://prove2.me/submissions/9058e461-f24e-45f1-9ce5-e3b53052099c

import Theorems.hex_0c.hex_8e.Thm_Kyprianou_Ch10_LampertiRepair_avram_deterministic_full_future
import Theorems.hex_2a.hex_3e.Thm_Kyprianou_Ch10_LampertiRepair_affine_reflected_driver_exact_full_future
import Definitions.hex_30.hex_bb.Def_Kyprianou_Ch10_Core04
import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
import Mathlib.MeasureTheory.Integral.Prod
import Theorems.hex_43.hex_16.Thm_Kyprianou_Ch10_LampertiRepair_actual_negative_levy_model_for_branching_triplet
import Theorems.hex_fb.hex_c3.Thm_Kyprianou_Ch10_LampertiRepair_reflect_actual_negative_levy_to_positive_family
import Theorems.hex_36.hex_ad.Thm_Kyprianou_Ch10_LampertiRepair_actual_exponential_killing_clock_all_rates
import Theorems.hex_a7.hex_3b.Thm_Kyprianou_Ch10_LampertiRepair_actual_independent_exponential_product_driver
import Theorems.hex_5e.hex_c2.Thm_Kyprianou_Ch10_LampertiRepair_actual_driver_strict_negative_regularity
import Theorems.hex_ee.hex_28.Thm_Kyprianou_Ch10_LampertiRepair_raw_strict_negative_passage_from_encoded_rational_observer
import Theorems.hex_8a.hex_af.Thm_AvramDividend_Classical_rightContinuous_measurable_sections_joint_evaluation

open MeasureTheory ProbabilityTheory Set Filter Function Kyprianou.Ch10
open scoped ENNReal NNReal Topology
set_option autoImplicit false

theorem solution (T : Mechanism.Parameters) :
    ∃ (Ω : Type) (m : MeasurableSpace Ω),
      letI : MeasurableSpace Ω := m
      ∃ (D : Levy.PositiveJumpPaths Ω) (Q : Measure Mass)
        (X : Levy.PositiveJumpPaths (Ω × Mass)),
        IsProbabilityMeasure Q ∧ Nonempty Ω ∧
        Levy.HasLevyLaw D ∧
        (∀ d q : Time,
          (∫⁻ w, ENNReal.ofReal (Real.exp (-((q : ℝ) * D.path d w))) ∂D.law 0) =
            ENNReal.ofReal (Real.exp ((d : ℝ) * (Mechanism.psi T q + (T.killing : ℝ))))) ∧
        Killing.HasExponentialKilling Q id T.killing ∧
        (∀ x, X.law x = (D.law x).prod Q) ∧ (∀ t p, X.path t p = D.path t p.1) ∧
        Levy.HasLevyLaw X ∧
        Measurable (fun u : Time × (Ω × Mass) => X.path u.1 u.2) ∧
        IndependentKilling X Prod.snd ∧ HasKilledLaplaceExponent X Prod.snd T ∧
        Killing.HasExponentialKilling (X.law 0) Prod.snd T.killing ∧
        (∀ x : ℝ, (¬ ∀ᵐ w ∂D.law x, Monotone (fun t => D.path t w)) →
          ∀ᵐ z ∂X.law 0, Levy.firstStrictNegative X.path z = 0) ∧
        (∀ x a, IndepFun (fun w t => D.path (min t a) w)
          (fun w t => D.path (a+t) w - D.path a w) (D.law x) ∧
          (D.law x).map (fun w t => D.path (a+t) w-D.path a w) =
            (D.law 0).map (fun w t => D.path t w)) := by
  obtain ⟨Ω,m,P,F,L,hψ⟩ := Kyprianou.Ch10.LampertiRepair.actual_negative_levy_model_for_branching_triplet T
  letI : MeasurableSpace Ω := m
  letI := L.isProbability
  obtain ⟨D,hDP,hDR,hDL,hRaw,hNon⟩ := Kyprianou.Ch10.LampertiRepair.reflect_actual_negative_levy_to_positive_family P F L T hψ
  obtain ⟨Q,hQ,hKill⟩ := Kyprianou.Ch10.LampertiRepair.actual_exponential_killing_clock_all_rates T.killing
  letI : IsProbabilityMeasure Q := hQ
  obtain ⟨X,hXP,hXR,hXL,hXI,hExp,hK⟩ :=
    Kyprianou.Ch10.LampertiRepair.actual_independent_exponential_product_driver D hDL Q id measurable_id T hKill hRaw
  have hn : Nonempty Ω := by
    rcases isEmpty_or_nonempty Ω with h | h
    · letI : IsEmpty Ω := h
      have E : P (Set.univ : Set Ω) = 0 := by
        rw [show (Set.univ : Set Ω) = ∅ from Set.eq_empty_of_isEmpty _,measure_empty]
      rw [measure_univ] at E
      exact (one_ne_zero E).elim
    · exact h
  have hJoint : Measurable (fun u : Time × ((ℝ × Ω) × Mass) => X.path u.1 u.2) :=
    AvramDividend.Classical.rightContinuous_measurable_sections_joint_evaluation X.path
      X.coordinate_measurable hXL.1
  refine ⟨ℝ × Ω,inferInstance,D,Q,X,hQ,⟨(0,Classical.choice hn)⟩, hDL,hRaw,hKill,hXP,hXR,hXL,hJoint,?_,?_,?_,?_,?_⟩
  · exact hXI
  · exact hExp
  · exact hK 0
  · intro x hn
    let V (t : Time) (w : Ω) := -L.X t w
    have hV (t : Time) : Measurable (V t) := ((L.adapted t).mono (F.le t) le_rfl).neg
    have hVr (w : Ω) (t : Time) : ContinuousWithinAt (fun u => V u w) (Ici t) t := (L.rightCont w t).neg
    have hVne : ¬ ∀ᵐ w ∂P, Monotone (fun t => V t w) := by
      intro h
      apply hNon x hn
      filter_upwards [h] with w hw
      intro s t hst
      exact neg_le_neg_iff.mp (hw hst)
    have hVτ := Kyprianou.Ch10.LampertiRepair.actual_driver_strict_negative_regularity P F L V
      (fun t w => by simp [V]) (Kyprianou.Ch10.LampertiRepair.raw_strict_negative_passage_from_encoded_rational_observer V hV hVr) hVne
    have hStart : ∀ᵐ p ∂(Measure.dirac (0:ℝ)).prod P, p.1 = 0 := by
      have H : ∀ᵐ y ∂Measure.dirac (0:ℝ), y = 0 := by simp [ae_dirac_eq]
      exact Measure.quasiMeasurePreserving_fst.ae H
    have hDτ : ∀ᵐ p ∂D.law 0, Levy.firstStrictNegative D.path p = 0 := by
      rw [hDP]
      filter_upwards [hStart,Measure.quasiMeasurePreserving_snd.ae hVτ] with p ha hτ
      have hEq : (fun t => D.path t p) = fun t => V t p.2 := by
        funext t
        rw [hDR,ha]
        simp [V]
      have he := congrArg (fun g : Time → ℝ =>
        sInf {t : Mass | t ≠ ⊤ ∧ g t.toNNReal < 0}) hEq
      change sInf {t : Mass | t ≠ ⊤ ∧ D.path t.toNNReal p < 0} = 0
      rw [he]
      exact hτ
    rw [hXP]
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae hDτ] with p hp
    unfold Levy.firstStrictNegative at *
    simpa only [hXR] using hp
  · have hM (t : Time) : Measurable (L.X t) := (L.adapted t).mono (F.le t) le_rfl
    exact Kyprianou.Ch10.LampertiRepair.affine_reflected_driver_exact_full_future P L.X hM
      (fun a => (Kyprianou.Ch10.LampertiRepair.avram_deterministic_full_future P L a).1)
      (fun a => (Kyprianou.Ch10.LampertiRepair.avram_deterministic_full_future P L a).2) D hDP hDR
