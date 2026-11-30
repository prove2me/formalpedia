-- Prove2me | solution 1 for Kyprianou.Ch05.positiveTailBoundedAntitoneExtensionV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-27T20:27:16.32988+00:00
-- url     : https://prove2.me/submissions/1ad01979-9a21-4e6e-aa48-ec0ce7aaeecd

import Mathlib
import Definitions.hex_d8.hex_0e.Def_Kyprianou_Ch05_RenewalMeasure
open MeasureTheory Filter Set
open scoped NNReal ENNReal
set_option autoImplicit false
open Kyprianou.Ch05
/-- Extend the positive tail to a bounded antitone function on the whole line. -/
theorem solution
    (Pi : Measure Real) (a : Real) (ha : 0 < a)
    (hfin : ∀ r : Real, 0 < r → Pi (Ioi r) ≠ ⊤) :
    let C : Real := max 1 (Pi (Ioi a)).toReal
    let g : Real → Real := fun t => (Pi (Ioi (max a (t+a)))).toReal / C
    0 < C ∧ Antitone g ∧ (∀ t, 0 ≤ g t) ∧ (∀ t, g t ≤ 1) ∧
      (∀ t : Real, 0 ≤ t → g t = (Pi (Ioi (t+a))).toReal / C) := by
  dsimp only
  let C : Real := max 1 (Pi (Ioi a)).toReal
  have hC : 0 < C := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  refine ⟨hC, ?_, ?_, ?_, ?_⟩
  · intro s t hst
    apply div_le_div_of_nonneg_right _ hC.le
    apply ENNReal.toReal_mono (hfin _ (ha.trans_le (le_max_left _ _)))
    exact measure_mono (Ioi_subset_Ioi (max_le_max le_rfl ((by linarith : s+a ≤ t+a))))
  · intro t
    exact div_nonneg ENNReal.toReal_nonneg hC.le
  · intro t
    apply (div_le_one hC).mpr
    exact (ENNReal.toReal_mono (hfin a ha)
      (measure_mono (Ioi_subset_Ioi (le_max_left _ _)))).trans (le_max_right _ _)
  · intro t ht
    rw [max_eq_right (by linarith : a ≤ t+a)]
