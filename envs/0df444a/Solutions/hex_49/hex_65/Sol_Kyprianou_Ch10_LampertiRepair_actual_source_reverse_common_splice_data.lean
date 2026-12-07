-- Prove2me | solution 1 for Kyprianou.Ch10.LampertiRepair.actual_source_reverse_common_splice_data
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-07T15:32:07.945316+00:00
-- url     : https://prove2.me/submissions/877644b8-d229-443f-8b9b-c71c2e95a1c6

import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Topology.Order.DenselyOrdered
import Mathlib.Topology.Separation.Hausdorff
import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Topology.Algebra.MetricSpace.Lipschitz
import Definitions.hex_30.hex_bb.Def_Kyprianou_Ch10_Core04
import Mathlib.Data.Finset.Max
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.MeasureTheory.Measure.GiryMonad
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.Topology.Instances.NNReal.Lemmas
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.MeasureTheory.Integral.Lebesgue.Sub
import Definitions.hex_8f.hex_65.Def_Kyprianou_Ch10_Core02
import Mathlib.Topology.Order.LeftRightNhds
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Probability.Process.Stopping
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.Probability.Process.Filtration
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Theorems.hex_6d.hex_53.Thm_Kyprianou_Ch10_LampertiRepair_actual_source_reverse_endpoint_geometry
import Theorems.hex_53.hex_ac.Thm_Kyprianou_Ch10_LampertiRepair_original_ordered_inverse_stopped_history_carries_reverse_observations
import Theorems.hex_6a.hex_2a.Thm_Kyprianou_Ch10_LampertiRepair_joint_reverse_occupation_inverse_version
import Theorems.hex_d6.hex_c4.Thm_Kyprianou_Ch10_LampertiRepair_joint_population_and_inverse_versions_give_joint_reverse_population
import Theorems.hex_db.hex_19.Thm_Kyprianou_Ch10_LampertiRepair_reverse_splice_geometry_with_common_measurable_version
import Theorems.hex_fc.hex_d3.Thm_Kyprianou_Ch10_LampertiRepair_zero_splice_history_observability_from_coordinate_versions
import Theorems.hex_08.hex_37.Thm_Kyprianou_Ch10_LampertiRepair_normalized_history_stable_under_common_versions
import Theorems.hex_5a.hex_3a.Thm_Kyprianou_Ch10_Grey_population_natural_past
import Theorems.hex_43.hex_d9.Thm_Kyprianou_Ch10_Grey_joint_population_version

open MeasureTheory ProbabilityTheory Set Filter Function Kyprianou.Ch10
open scoped ENNReal NNReal Topology
set_option autoImplicit false

theorem solution {Ω : Type} [m : MeasurableSpace Ω] (Y : CSBPRaw Ω)
    (hB : HasBranching Y) (hM : HasPathMarkov Y) (hY : HasCadlagPaths Y)
    (T : Mechanism.Parameters) (hID : HasIdentifiedMechanism Y T) (x : Time) (hx : 0 < x)
    (F : Filtration Time m) (hF : ∀ a, F a = naturalPast Y a)
    (θ : Mass → Ω → Mass) (hθ : ∀ a, IsStoppingTime F.rightCont (θ a))
    (hθEq : ∀ᵐ w ∂Y.law x, ∀ a, θ a w = Clock.inverse (Clock.occupation Y.process w) a)
    (hθMono : ∀ w, Monotone (fun a => θ a w))
    (hNorm : ∀ q : Time, 0 < q → ∀ a b : Time, a ≤ b →
      ∀ A : Set Ω, MeasurableSet[(hθ (a : Mass)).measurableSpace] A →
      let e (w : Ω) := sInf {t : Mass | t ≠ ⊤ ∧ (Y.process t.toNNReal w = 0 ∨ Y.process t.toNNReal w = ⊤)}
      let L (w : Ω) := if e w = ⊤ then Progeny.total Y.process w
        else Clock.occupation Y.process w (e w).toNNReal
      let U (s : Mass) (w : Ω) := if θ s w = ⊤ then 0 else Y.process (θ s w).toNNReal w
      let S (v : Time) (w : Ω) := (expNegMass q (U v w)).toReal -
        Mechanism.psi T q * ∫ s in Ioc (0 : ℝ) (min (v : Mass) (L w)).toReal,
          (expNegMass q (U (ENNReal.ofReal s) w)).toReal
      (∫ w in A, S a w ∂Y.law x) = ∫ w in A, S b w ∂Y.law x) :
    ∃ (G : Filtration Time m) (V V' : Time → Ω → Mass) (L L₀ : Ω → Mass) (Z : Ω → Bool),
      Measurable (fun u : Time × Ω => V u.1 u.2) ∧ Measurable L₀ ∧
      (∀ a, Measurable[G a] (V' a)) ∧ (∀ a, V' a =ᵐ[Y.law x] V a) ∧
      (∀ w, V 0 w = (x : Mass)) ∧
      (∀ w, L₀ w = if Z w then L w else ⊤) ∧
      (∀ w (t : Time), (t : Mass) < L w → V t w ≠ 0 ∧ V t w ≠ ⊤) ∧
      (∀ w (t : Time), L w ≤ (t : Mass) → V t w = if Z w then 0 else ⊤) ∧
      (∀ w (t : Time), L₀ w ≠ ⊤ → V t w ≠ ⊤) ∧
      (∀ w (a b : Time), a ≤ b → V a w = ⊤ → V b w = ⊤) ∧
      (∀ a : Time, ∃ D : Set Ω, MeasurableSet[G a] D ∧
        ∀ᵐ w ∂Y.law x, w ∈ D ↔ (a : Mass) ≤ L₀ w) ∧
      (∀ᵐ w ∂Y.law x,
        (∀ t : Time,
          let a := Clock.inverse (Clock.occupation Y.process w) (t : Mass)
          V t w = if a = ⊤ then 0 else Y.process a.toNNReal w) ∧
        let e := sInf {t : Mass | t ≠ ⊤ ∧ (Y.process t.toNNReal w = 0 ∨ Y.process t.toNNReal w = ⊤)}
        L w = (if e = ⊤ then Progeny.total Y.process w else Clock.occupation Y.process w e.toNNReal) ∧
        (Z w = true ↔ ¬ (e ≠ ⊤ ∧ Y.process e.toNNReal w = ⊤))) ∧
      ∀ q : Time, 0 < q → ∀ a b : Time, a ≤ b →
        ∀ A : Set Ω, MeasurableSet[G a] A →
        let S (v : Time) (w : Ω) :=
          (expNegMass q (V v w)).toReal - Mechanism.psi T q *
            ∫ u in (0:ℝ)..(min (v : Mass) (L w)).toReal,
              (expNegMass q (V (Real.toNNReal u) w)).toReal
        (∫ w in A, S b w ∂Y.law x) = ∫ w in A, S a w ∂Y.law x := by
  classical
  let P := Y.law x
  letI : IsProbabilityMeasure P := Y.probability x
  let A (w : Ω) := Clock.occupation Y.process w
  let e (w : Ω) := sInf {t : Mass | t ≠ ⊤ ∧ (Y.process t.toNNReal w = 0 ∨ Y.process t.toNNReal w = ⊤)}
  let L (w : Ω) := if e w = ⊤ then Progeny.total Y.process w else A w (e w).toNNReal
  let Z (w : Ω) : Bool := !decide (e w ≠ ⊤ ∧ Y.process (e w).toNNReal w = ⊤)
  let H₀ (s : Mass) (w : Ω) := if θ s w = ⊤ then 0 else Y.process (θ s w).toNNReal w
  have hAd (t : Time) : Measurable[F.rightCont t] (Y.process t) := by
    exact (show Measurable[F t] (Y.process t) from by
      rw [hF]
      exact (Kyprianou.Ch10.Grey.population_natural_past Y).2.2 t t le_rfl).mono
        (Filtration.le_rightCont F t) le_rfl
  obtain ⟨G,V',hG,hVG,hVeq⟩ := Kyprianou.Ch10.LampertiRepair.original_ordered_inverse_stopped_history_carries_reverse_observations
    P F Y.process hAd ((hY x).mono fun _ h => h.1) θ hθ hθMono
  obtain ⟨Y₁,hY₁,hY₁eq⟩ := Kyprianou.Ch10.Grey.joint_population_version Y hY
  have hθm (r : Mass) : Measurable (θ r) := by
    apply measurable_of_Iio
    intro b
    by_cases h : b = ⊤
    · have he : θ r ⁻¹' Iio b = ⋃ n : ℕ, {w | θ r w ≤ (↑(n : Time) : Mass)} := by
        ext w
        rw [h,mem_iUnion]
        change θ r w < ⊤ ↔ _
        constructor
        · intro H
          obtain ⟨n,hn⟩ := exists_nat_ge (θ r w).toNNReal
          refine ⟨n,?_⟩
          change θ r w ≤ ((n : Time) : Mass)
          rw [← ENNReal.coe_toNNReal H.ne]
          exact ENNReal.coe_le_coe.mpr hn
        · rintro ⟨n,hn⟩
          exact hn.trans_lt ENNReal.coe_lt_top
      rw [he]
      exact MeasurableSet.iUnion (fun n => (F.rightCont.le n) _ ((hθ r).measurableSet_le n))
    · rw [← ENNReal.coe_toNNReal h]
      exact (F.rightCont.le b.toNNReal) _ ((hθ r).measurableSet_lt b.toNNReal)
  obtain ⟨θ₁,hθ₁,hθ₁eq⟩ := Kyprianou.Ch10.LampertiRepair.joint_reverse_occupation_inverse_version P A θ hθm hθEq
  obtain ⟨V₁,hV₁,hV₁eq⟩ := Kyprianou.Ch10.LampertiRepair.joint_population_and_inverse_versions_give_joint_reverse_population
    P Y.process Y₁ hY₁ (hY₁eq x) θ₁ hθ₁ hθ₁eq
  have hGeom₀ := Kyprianou.Ch10.LampertiRepair.actual_source_reverse_endpoint_geometry Y hB hM hY T hID x hx
  have hGeom : ∀ᵐ w ∂P, V₁ (0,w) = (x : Mass) ∧
      (∀ t : Time, (t : Mass) < L w → V₁ (t,w) ≠ 0 ∧ V₁ (t,w) ≠ ⊤) ∧
      (∀ t : Time, L w ≤ (t : Mass) → V₁ (t,w) = if Z w then 0 else ⊤) := by
    filter_upwards [hGeom₀,hV₁eq] with w hw he
    simpa only [he] using hw
  obtain ⟨V,L',L₀,Z',hV,hL₀,hEq,hV0,hCl,hPre,hPost,hZero,hCem,hZeroClock⟩ :=
    Kyprianou.Ch10.LampertiRepair.reverse_splice_geometry_with_common_measurable_version P (fun t w => V₁ (t,w)) hV₁ L Z x hx hGeom
  have hMatch : ∀ᵐ w ∂P, (∀ t : Time, V t w = H₀ t w) ∧ L' w = L w := by
    filter_upwards [hV₁eq,hEq,hθEq] with w h₁ h₂ hθw
    exact ⟨fun t => (h₂.1 t).trans (by rw [h₁ t]; simp [H₀,hθw,A]),h₂.2.1⟩
  have hAdEq (t : Time) : V' t =ᵐ[P] V t := by
    filter_upwards [hVeq t,hMatch] with w h₁ h₂
    exact h₁.trans (h₂.1 t).symm
  have hPast (a : Time) := Kyprianou.Ch10.LampertiRepair.zero_splice_history_observability_from_coordinate_versions P G V V' hVG hAdEq L₀
    (Eventually.of_forall hZeroClock) a
  refine ⟨G,V,V',L',L₀,Z',hV,hL₀,hVG,hAdEq,hV0,hCl,hPre,hPost,hZero,hCem,hPast,?_,?_⟩
  · filter_upwards [hV₁eq,hEq] with w h₁ h₂
    refine ⟨fun t => (h₂.1 t).trans (h₁ t),h₂.2.1,?_⟩
    rw [h₂.2.2]
    let d : Prop := e w ≠ ⊤ ∧ Y.process (e w).toNNReal w = ⊤
    change (!decide d) = true ↔ ¬d
    by_cases h : d <;> simp [h]
  · refine Kyprianou.Ch10.LampertiRepair.normalized_history_stable_under_common_versions P G H₀ V L L' hMatch T ?_
    intro q hq a b hab C hC
    exact hNorm q hq a b hab C (hG a ▸ hC)
