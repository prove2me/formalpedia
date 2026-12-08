-- Prove2me | solution 1 for Noba2018.Periodic.Bridges.first_arrival_killed_submeasure_weak
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-08T19:44:49.672605+00:00
-- url     : https://prove2.me/submissions/e98275b9-7f96-4249-92b3-50651dff2255

import Theorems.hex_61.hex_68.Thm_Noba2018_Periodic_Bridges_independent_exp_clock_avoids_path_time
import Definitions.hex_01.hex_96.Def_Noba2018_Periodic_Model
import Definitions.hex_66.hex_c0.Def_Kyprianou_Ch08_StageCFoundation_D
import Theorems.hex_e0.hex_1a.Thm_Kyprianou_Ch08_StageB_strict_passage_extended_clocks_measurable
import Theorems.hex_8a.hex_af.Thm_AvramDividend_Classical_rightContinuous_measurable_sections_joint_evaluation
import Theorems.hex_ec.hex_7b.Thm_Noba2018_Periodic_Bridges_discounted_independent_arrival_density
import Mathlib.Tactic
open MeasureTheory ProbabilityTheory Filter Set AvramDividend.Classical Noba2018.Periodic
open Kyprianou.Ch08 Kyprianou.Ch08.StageB
open scoped NNReal ENNReal Topology _root_.Classical
set_option autoImplicit false
noncomputable section

theorem solution {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (L : SpectrallyNegativeLevy P 𝓕)
    (q r x : ℝ) (hr : 0 < r)
    (T : ℕ → Ω → ℝ≥0) (hT : IsObservationClock L r T)
    (hExp : HasLaw (fun w => (T 0 w : ℝ)) (expMeasure r) P)
    (U : Measure ℝ) (hU : IsHalflineKilledResolvent P (shifted L.X x) (q+r) U)
    (A : Set ℝ) (hA : MeasurableSet A) :
    (∫⁻ w, if (T 0 w : WithTop ℝ≥0) ≤ tauMinus (shifted L.X x) 0 w ∧
        x+L.X (T 0 w) w ∈ A then ENNReal.ofReal (Real.exp (-q*(T 0 w : ℝ))) else 0 ∂P) =
      ENNReal.ofReal r * U A := by
  letI : IsProbabilityMeasure P := L.isProbability
  let trace (w : Ω) : ℝ≥0 → ℝ := fun t => L.X t w
  let S := Set.range trace
  let κ (w : Ω) : S := ⟨trace w,⟨w,rfl⟩⟩
  let Y (t : ℝ≥0) (w : S) : ℝ := x+w.val t
  let Q : Measure S := P.map κ
  let time (w : Ω) : ℝ := T 0 w
  have hm (t : ℝ≥0) : Measurable (L.X t) := (L.adapted t).mono (𝓕.le t) le_rfl
  have htrace : Measurable trace := measurable_pi_lambda _ hm
  have hκ : Measurable κ := htrace.subtype_mk
  letI : IsProbabilityMeasure Q := Measure.isProbabilityMeasure_map hκ.aemeasurable
  have ht : Measurable time := measurable_subtype_coe.comp (hT.2.1 0)
  have hindi : IndepFun trace time P := by
    exact hT.2.2.2.2.2.1.symm.comp measurable_id
      ((measurable_subtype_coe : Measurable (fun t : ℝ≥0 => (t:ℝ))).comp (measurable_pi_apply 0))
  have hind : IndepFun κ time P := by
    rw [indepFun_iff_measure_inter_preimage_eq_mul]
    intro B C hB hC
    obtain ⟨B',hB',rfl⟩ := hB
    exact hindi.measure_inter_preimage_eq_mul _ _ hB' hC
  have hLaw : P.map (fun w => (κ w,time w)) = Q.prod (expMeasure r) := by
    rw [hind.map_prod_eq_prod_map_map hκ.aemeasurable ht.aemeasurable]
    change Q.prod (P.map (fun w => (T 0 w : ℝ))) = Q.prod (expMeasure r)
    rw [hExp.map_eq]
  have hYm (t : ℝ≥0) : Measurable (Y t) :=
    measurable_const.add ((measurable_pi_apply t).comp measurable_subtype_coe)
  have hYR (w : S) (t : ℝ≥0) : ContinuousWithinAt (fun s => Y s w) (Ici t) t := by
    obtain ⟨v,hv⟩ := w.property
    change ContinuousWithinAt (fun s => x+w.val s) (Ici t) t
    rw [← hv]
    exact continuousWithinAt_const.add (L.rightCont v t)
  have hJoint : Measurable (fun p : ℝ≥0×S => Y p.1 p.2) :=
    rightContinuous_measurable_sections_joint_evaluation Y hYm hYR
  let τ (w : S) := (tauMinus Y 0 w : ℝ≥0∞)
  have hτ : Measurable τ := (strict_passage_extended_clocks_measurable Y 0 hYm hYR).2
  have hτκ (w : Ω) : τ (κ w) = tauMinus (shifted L.X x) 0 w := by
    rfl
  let B : Set (ℝ≥0×S) := {z | (z.1 : ℝ≥0∞) < τ z.2 ∧ Y z.1 z.2 ∈ A}
  let f : ℝ≥0×S → ℝ≥0∞ := B.indicator (fun _ => 1)
  have hB : MeasurableSet B :=
    (measurableSet_lt measurable_fst.coe_nnreal_ennreal (hτ.comp measurable_snd)).inter (hJoint hA)
  have hf : Measurable f := measurable_const.indicator hB
  have hM : Measurable (fun z : S×ℝ => ENNReal.ofReal (Real.exp (-q*z.2))*f (z.2.toNNReal,z.1)) :=
    (((measurable_const.mul measurable_snd).exp).ennreal_ofReal).mul
      (hf.comp ((measurable_snd.real_toNNReal).prodMk measurable_fst))
  have hProd := lintegral_map (μ := P) hM (hκ.prodMk ht)
  rw [hLaw] at hProd
  have hRead (t : ℝ≥0) : (∫⁻ w, f (t,w) ∂Q) =
      P {w | (t : WithTop ℝ≥0) < tauMinus (shifted L.X x) 0 w ∧ shifted L.X x t w ∈ A} := by
    have hm : Measurable (fun w : S => f (t,w)) :=
      hf.comp (measurable_const.prodMk measurable_id)
    have hMap : (∫⁻ w, f (t,w) ∂Q) = ∫⁻ w, f (t,κ w) ∂P := lintegral_map hm hκ
    rw [hMap]
    let ev : Set Ω := {w : Ω | (t,κ w) ∈ B}
    have hEvt : MeasurableSet ev := (measurable_const.prodMk hκ) hB
    change (∫⁻ w, ev.indicator (fun _ => (1:ℝ≥0∞)) w ∂P) = _
    rw [lintegral_indicator_const hEvt,one_mul]
    congr 1
  have hIndτ : IndepFun time (fun w => τ (κ w)) P := (hind.symm.comp measurable_id hτ)
  have hAvoid := Noba2018.Periodic.Bridges.independent_exp_clock_avoids_path_time r hr time
    (fun w => τ (κ w)) hExp (hτ.comp hκ) hIndτ
  have hAE : ∀ᵐ w ∂P, (T 0 w : WithTop ℝ≥0) ≠ tauMinus (shifted L.X x) 0 w := by
    filter_upwards [hAvoid] with w hw
    intro he
    apply hw
    rw [hτκ]
    have hCo : ENNReal.ofReal (time w) = ((T 0 w : ℝ≥0) : ℝ≥0∞) := by simp [time]
    rw [hCo]
    exact he
  calc
    _ = ∫⁻ w, if (T 0 w : WithTop ℝ≥0) < tauMinus (shifted L.X x) 0 w ∧
        x+L.X (T 0 w) w ∈ A then ENNReal.ofReal (Real.exp (-q*(T 0 w : ℝ))) else 0 ∂P := by
      apply lintegral_congr_ae
      filter_upwards [hAE] with w hw
      apply if_congr
      · constructor
        · exact fun H => ⟨lt_of_le_of_ne H.1 hw,H.2⟩
        · exact fun H => ⟨H.1.le,H.2⟩
      · rfl
      · rfl
    _ = ∫⁻ w, ENNReal.ofReal (Real.exp (-q*time w))*f ((time w).toNNReal,κ w) ∂P := by
      congr 1
      funext w
      have hF : f (T 0 w,κ w) =
          if (T 0 w : WithTop ℝ≥0) < tauMinus (shifted L.X x) 0 w ∧
              x+L.X (T 0 w) w ∈ A then 1 else 0 := by
        have he : (T 0 w,κ w) ∈ B ↔
          (T 0 w : WithTop ℝ≥0) < tauMinus (shifted L.X x) 0 w ∧
              x+L.X (T 0 w) w ∈ A := Iff.rfl
        simp only [f,Set.indicator,he]
      simp only [time,Real.toNNReal_coe,hF]
      split <;> simp
    _ = _ := by
      refine hProd.symm.trans ((Noba2018.Periodic.Bridges.discounted_independent_arrival_density
        Q f hf q r hr).trans ?_)
      rw [hU.2 A hA]
      congr 1
      apply lintegral_congr
      intro t
      rw [hRead]
