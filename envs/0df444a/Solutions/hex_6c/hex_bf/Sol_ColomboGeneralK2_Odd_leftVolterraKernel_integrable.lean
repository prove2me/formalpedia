-- Prove2me | solution 1 for ColomboGeneralK2.Odd.leftVolterraKernel_integrable
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T01:42:06.488018+00:00
-- url     : https://prove2.me/submissions/7a1fe881-744e-4d6c-b399-5817844bee8e

import Definitions.hex_fa.hex_5d.Def_ColomboGeneralK2_OddOrderedChamber
import Definitions.hex_af.hex_a8.Def_ColomboGeneralK2_OddPairedSplitLimit
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Definitions.hex_40.hex_d9.Def_ColomboGeneralK2_OddVolterra
import Theorems.hex_7a.hex_30.Thm_ColomboGeneralK2_Odd_truncPow_of_nonpos
import Theorems.hex_f4.hex_3f.Thm_ColomboGeneralK2_Odd_truncPow_of_pos
attribute [local simp] ColomboGeneralK2.Odd.truncPow_of_nonpos
attribute [local simp] ColomboGeneralK2.Odd.truncPow_of_pos


section
namespace ColomboGeneralK2.Odd
open MeasureTheory
open scoped BigOperators Pointwise
noncomputable section
private theorem leftVolterraKernel_as_indicator (q : Nat) (x s a : Real) :
    truncPow q (a - x) * strictStep a s =
      Set.indicator (Set.Ioo x s) (fun y : Real ↦ (y - x) ^ q) a := by
  by_cases hax : x < a
  · by_cases has : a < s
    · rw [Set.indicator_of_mem (show a ∈ Set.Ioo x s from ⟨hax, has⟩),
        truncPow_of_pos (sub_pos.mpr hax),
        strictStep_of_lt has, mul_one]
    · have hsa : s ≤ a := le_of_not_gt has
      rw [Set.indicator_of_notMem (fun h ↦ has h.2), strictStep_of_le hsa, mul_zero]
  · have hxa : a ≤ x := le_of_not_gt hax
    rw [Set.indicator_of_notMem (fun h ↦ hax h.1),
      truncPow_of_nonpos (sub_nonpos.mpr hxa), zero_mul]
end
end ColomboGeneralK2.Odd
end

set_option autoImplicit true
open ColomboGeneralK2 ColomboGeneralK2.Odd
open MeasureTheory
open scoped BigOperators Pointwise
noncomputable section
namespace ColomboGeneralK2.Odd
theorem _root_.solution (q : Nat) (x s : Real) :
    Integrable (fun a : Real ↦ truncPow q (a - x) * strictStep a s) := by
  rw [show (fun a : Real ↦ truncPow q (a - x) * strictStep a s) =
      Set.indicator (Set.Ioo x s) (fun a : Real ↦ (a - x) ^ q) by
    funext a
    exact leftVolterraKernel_as_indicator q x s a]
  exact (((continuous_id.sub continuous_const).pow q).integrableOn_Icc.mono_set
    Set.Ioo_subset_Icc_self).integrable_indicator measurableSet_Ioo
end ColomboGeneralK2.Odd
