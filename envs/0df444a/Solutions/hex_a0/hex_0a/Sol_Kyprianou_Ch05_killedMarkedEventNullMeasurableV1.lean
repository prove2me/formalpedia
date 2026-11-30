-- Prove2me | solution 1 for Kyprianou.Ch05.killedMarkedEventNullMeasurableV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-27T17:05:06.324485+00:00
-- url     : https://prove2.me/submissions/2bad73a4-ccac-435f-851e-0ac2fa6d0af2

import Theorems.hex_ec.hex_1f.Thm_Kyprianou_Ch05_strictKilledClockFromUnkilledV1
import Theorems.hex_d6.hex_d7.Thm_Kyprianou_Ch02_cadlagWholePathAEMeasurableOfCoordinatesV1
import Theorems.hex_b6.hex_12.Thm_Kyprianou_Ch02_levyCoordinateAEMeasurableV1
import Mathlib
import Definitions.hex_54.hex_7a.Def_Kyprianou_Ch05_KilledSubordinatorPotential
import Definitions.hex_d0.hex_4a.Def_Kyprianou_Ch05_FirstPassageObservables
open MeasureTheory Filter ProbabilityTheory
open scoped NNReal ENNReal
set_option autoImplicit false
open Set Topology Kyprianou.Ch05
open scoped Classical Topology
/-- A finite killed passage event with a measurable stopped-value mark is null measurable via the universal path clock and right evaluation. -/
theorem solution
    {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (Y : NNReal → Omega → ℝ) (death : Omega → WithTop NNReal)
    (eta : ℝ) (hKilled : IsKilledSubordinator P Y death eta)
    (T : ℝ × (NNReal → ℝ) → ENNReal) (hTm : Measurable T)
    (hT : ∀ x f, 0 < x → Monotone f → f 0 = 0 →
      T (x,f) = sInf ((fun t : NNReal => (t : ENNReal)) ''
        {t : NNReal | 0 < t ∧ x < f t}))
    (E : (NNReal → ℝ) × NNReal → ℝ) (hEm : Measurable E)
    (hE : ∀ f : NNReal → ℝ, (∀ t, ContinuousWithinAt f (Ici t) t) →
      ∀ t, E (f,t) = f t)
    (x : ℝ) (hx : 0 < x) (B : Set ℝ) (hB : MeasurableSet B) :
    NullMeasurableSet {w | PassageFinite Y death x w ∧
      Y (passageFiniteTime Y death x w) w ∈ B} P := by
  classical
  let Tx : (NNReal → ℝ) → ENNReal := fun f => T (x,f)
  have hTx : Measurable Tx := hTm.comp (measurable_const.prodMk measurable_id)
  let C : Set (NNReal → ℝ) := {f | E (f,(Tx f).toNNReal) ∈ B}
  have hC : MeasurableSet C := hB.preimage (hEm.comp
    (measurable_id.prodMk (ENNReal.measurable_toNNReal.comp hTx)))
  have hEq : {w | PassageFinite Y death x w ∧ Y (passageFiniteTime Y death x w) w ∈ B} =ᵐ[P]
      {w | (fun t => Y t w) ∈ C ∧ Tx (fun t => Y t w) < (death w : ENNReal)} := by
    filter_upwards [hKilled.1.2,hKilled.1.1.cadlag_ae] with w hm hc
    let f : NNReal → ℝ := fun t => Y t w
    have hz : f 0 = 0 := congrFun hKilled.1.1.start_zero w
    have hclock := strictKilledClockFromUnkilledV1 Y death x w (Tx f) (hT x f hx hm hz)
    apply propext
    change (PassageFinite Y death x w ∧ Y (passageFiniteTime Y death x w) w ∈ B) ↔
      (E (f,(Tx f).toNNReal) ∈ B ∧ Tx f < (death w : ENNReal))
    by_cases hd : Tx f < (death w : ENNReal)
    · rw [if_pos hd] at hclock
      have hf : PassageFinite Y death x w := by
        intro ht
        rw [ht] at hclock
        exact (ne_of_lt (hd.trans_le le_top)) hclock.symm
      have ht : passageFiniteTime Y death x w = (Tx f).toNNReal :=
        congrArg ENNReal.toNNReal hclock
      rw [ht,hE f (fun t => (hc t).1)]
      exact ⟨fun h => ⟨h.2,hd⟩,fun h => ⟨hf,h.1⟩⟩
    · rw [if_neg hd] at hclock
      exact ⟨fun h => False.elim (h.1 hclock),fun h => False.elim (hd h.2)⟩
  have hW : AEMeasurable (fun w t => Y t w) P :=
    Kyprianou.Ch02.cadlagWholePathAEMeasurableOfCoordinatesV1 P Y hKilled.1.1.cadlag_ae
      (Kyprianou.Ch02.levyCoordinateAEMeasurableV1 P Y hKilled.1.1)
  have hm : NullMeasurableSet {w | (fun t => Y t w) ∈ C ∧
      Tx (fun t => Y t w) < (death w : ENNReal)} P := by
    have hC' := hW.nullMeasurableSet_preimage hC
    have hD := hTx.comp_aemeasurable hW
    have hd : AEMeasurable (fun w => (death w : ENNReal)) P :=
      hKilled.2.2.1.aemeasurable
    exact hC'.inter (nullMeasurableSet_lt hD hd)
  exact hm.congr hEq.symm
