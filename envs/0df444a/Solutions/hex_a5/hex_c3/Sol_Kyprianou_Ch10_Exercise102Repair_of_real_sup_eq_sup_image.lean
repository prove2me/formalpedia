-- Prove2me | solution 1 for Kyprianou.Ch10.Exercise102Repair.of_real_sup_eq_sup_image
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-07T01:48:01.553994+00:00
-- url     : https://prove2.me/submissions/7171a586-e46e-407e-b4bd-44b6d4336994

import Mathlib.Topology.Instances.ENNReal.Lemmas
import Definitions.hex_25.hex_03.Def_AvramDividend_Classical_Reflection
import Theorems.hex_3b.hex_ff.Thm_AvramDividend_Classical_levy_path_bddBelow_finite_horizon

open MeasureTheory Set
open scoped NNReal ENNReal
set_option autoImplicit false

theorem solution (S : Set ℝ) (hne : S.Nonempty) (hb : BddAbove S) :
    ENNReal.ofReal (sSup S) = sSup (ENNReal.ofReal '' S) := by
  apply le_antisymm
  · by_cases ht : sSup (ENNReal.ofReal '' S) = ⊤
    · rw [ht]; exact le_top
    · rw [ENNReal.ofReal_le_iff_le_toReal ht]
      exact csSup_le hne fun a ha =>
        (ENNReal.ofReal_le_iff_le_toReal ht).mp (le_sSup
          (show ENNReal.ofReal a ∈ ENNReal.ofReal '' S from ⟨a,ha,rfl⟩))
  · apply sSup_le
    rintro _ ⟨a,ha,rfl⟩
    exact ENNReal.ofReal_le_ofReal (le_csSup hb ha)

