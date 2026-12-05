-- Prove2me | solution 1 for Kyprianou.Ch08.StageB.lower_passage_contact_eq_reflected_creeping
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-05T11:39:55.851839+00:00
-- url     : https://prove2.me/submissions/fa120744-1450-49ef-877c-5175af8a80e0

import Definitions.hex_c8.hex_47.Def_Kyprianou_Ch08_StageCFoundation_B
import Definitions.hex_d0.hex_4a.Def_Kyprianou_Ch05_FirstPassageObservables

set_option autoImplicit false
open MeasureTheory Set Filter
open scoped NNReal ENNReal
open Kyprianou.Ch08 Kyprianou.Ch05

/-- A lower contact event and upper creeping for the reflected measurable
version agree at every level, without any rescaling. -/
theorem solution {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    (X Y : ℝ≥0 → Ω → ℝ) (hp : ∀ᵐ ω ∂P, ∀ t, Y t ω = X t ω)
    (a : ℝ) :
    (P {ω | postPassageValue X (tauMinus X (-a) ω) ω = some (-a)}).toReal =
      creepingProbability P (fun t ω => -Y t ω)
        (fun _ => (⊤ : WithTop ℝ≥0)) a := by
  let death : Ω → WithTop ℝ≥0 := fun _ => ⊤
  have hcut (y : ℝ) : a < -y ↔ y < -a := by constructor <;> intro h <;> linarith
  have hvalue (y : ℝ) : -y - a = 0 ↔ y = -a := by constructor <;> intro h <;> linarith
  have hs :
      {ω | postPassageValue X (tauMinus X (-a) ω) ω = some (-a)} =ᵐ[P]
      {ω | PassageFinite (fun t ω => -Y t ω) death a ω ∧
        Kyprianou.Ch05.passageOvershoot (fun t ω => -Y t ω) death a ω = 0} := by
    filter_upwards [hp] with ω hw
    have htime : strictUpcrossing (fun t w => -Y t w) death a ω =
        tauMinus X (-a) ω := by
      unfold strictUpcrossing tauMinus
      apply congrArg sInf
      ext T
      simp only [mem_image, mem_ofPred_eq, death, WithTop.coe_lt_top, true_and, hcut, hw]
      exact ⟨fun ⟨t, ⟨ht, hv⟩, he⟩ => ⟨t, ht, he, hv⟩,
        fun ⟨t, ht, he, hv⟩ => ⟨t, ⟨ht, hv⟩, he⟩⟩
    apply propext
    change (_ = some (-a)) ↔
      (PassageFinite (fun t ω => -Y t ω) death a ω ∧
      Kyprianou.Ch05.passageOvershoot (fun t ω => -Y t ω) death a ω = 0)
    simp only [PassageFinite, Kyprianou.Ch05.passageOvershoot, passageFiniteTime, htime]
    cases he : tauMinus X (-a) ω using WithTop.recTopCoe with
    | top => simp [postPassageValue]
    | coe t =>
        simp [postPassageValue, hvalue, hw]
        change X t ω = -a ↔ ((t : WithTop ℝ≥0) ≠ ⊤ ∧ X t ω = -a)
        exact ⟨fun h => ⟨WithTop.coe_ne_top, h⟩, And.right⟩
  exact congrArg ENNReal.toReal (measure_congr hs)
