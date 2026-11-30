-- Prove2me | solution 1 for Kyprianou.Ch07.Bridges.strictPassageStoppingTimeComplete
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-29T19:57:21.60839+00:00
-- url     : https://prove2.me/submissions/48e666bc-0218-4789-ae47-2b39800d9c38

import Theorems.hex_52.hex_65.Thm_Kyprianou_Ch06_Bridges_completedNaturalFiltrationForNormalisation
import Theorems.hex_5c.hex_7c.Thm_Kyprianou_Ch06_Bridges_realLevySourceToPublished
import Theorems.hex_77.hex_d4.Thm_Kyprianou_Ch03_entranceAndHittingAreStoppingTimes
import Definitions.hex_d0.hex_4a.Def_Kyprianou_Ch05_FirstPassageObservables
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem solution {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P] [P.IsComplete]
    (X : NNReal → Omega → Real)
    (hX : Kyprianou.Ch06.IsRealLevyProcess P X) :
    let Y : NNReal → Omega → Real := fun t w => if t = 0 then 0 else X t w
    ∃ F : Filtration NNReal (inferInstance : MeasurableSpace Omega),
      Kyprianou.Ch03.IsCompletedNaturalFiltration P Y F ∧
      ProbabilityTheory.IsLevyProcess Y P ∧
      F.IsRightContinuous ∧
      (∀ x : Real, IsStoppingTime F
        (Kyprianou.Ch05.strictUpcrossing X (fun _ => ⊤) x)) := by
  dsimp only
  obtain ⟨F, hF, hright, _⟩ :=
    Kyprianou.Ch06.Bridges.completedNaturalFiltrationForNormalisation P X hX
  have hY := Kyprianou.Ch06.Bridges.realLevySourceToPublished P X hX
  refine ⟨F, hF, hY, hright, ?_⟩
  intro x
  let Y : NNReal → Omega → Real := fun t w => if t = 0 then 0 else X t w
  let a := Kyprianou.Ch03.firstEntranceTime Y (Ioi x)
  let b := Kyprianou.Ch03.firstHittingTime Y (Ioi x)
  have ha : ∀ w, (a w != ⊤) = true →
      a w = (↑((a w).untopD (0 : NNReal)) : WithTop NNReal) := by
    intro w hw
    cases h : a w with
    | top => simp [h] at hw
    | coe t => rw [WithTop.untopD_coe]
  have hb : ∀ w, (b w != ⊤) = true →
      b w = (↑((b w).untopD (0 : NNReal)) : WithTop NNReal) := by
    intro w hw
    cases h : b w with
    | top => simp [h] at hw
    | coe t => rw [WithTop.untopD_coe]
  have hStop := (Kyprianou.Ch03.entranceAndHittingAreStoppingTimes
    P F Y hY hF (Ioi x) (Or.inl isOpen_Ioi)
    (fun w => (a w).untopD 0) (fun w => (b w).untopD 0) ha hb).2.1
  have he : Kyprianou.Ch05.strictUpcrossing X (fun _ => ⊤) x = b := by
    funext w
    unfold b Kyprianou.Ch05.strictUpcrossing Kyprianou.Ch03.firstHittingTime
    congr 1
    congr 1
    ext t
    simp only [Set.mem_ofPred_eq, WithTop.coe_lt_top, true_and, mem_Ioi]
    constructor <;> rintro ⟨ht, hx⟩ <;> refine ⟨ht, ?_⟩ <;>
      simpa [Y, ne_of_gt ht] using hx
  rw [he]
  exact hStop
