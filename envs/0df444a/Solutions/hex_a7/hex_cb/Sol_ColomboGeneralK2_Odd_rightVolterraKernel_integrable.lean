-- Prove2me | solution 1 for ColomboGeneralK2.Odd.rightVolterraKernel_integrable
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T01:42:08.159648+00:00
-- url     : https://prove2.me/submissions/6b96ac9e-2bda-4da5-a13e-3f65127a56a3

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
private theorem rightVolterraKernel_as_indicator (q : Nat) (u x b : Real) :
    truncPow q (x - b) * strictStep u b =
      Set.indicator (Set.Ioo u x) (fun y : Real ↦ (x - y) ^ q) b := by
  by_cases hub : u < b
  · by_cases hbx : b < x
    · rw [Set.indicator_of_mem (show b ∈ Set.Ioo u x from ⟨hub, hbx⟩),
        truncPow_of_pos (sub_pos.mpr hbx),
        strictStep_of_lt hub, mul_one]
    · have hxb : x ≤ b := le_of_not_gt hbx
      rw [Set.indicator_of_notMem (fun h ↦ hbx h.2),
        truncPow_of_nonpos (sub_nonpos.mpr hxb), zero_mul]
  · have hbu : b ≤ u := le_of_not_gt hub
    rw [Set.indicator_of_notMem (fun h ↦ hub h.1), strictStep_of_le hbu, mul_zero]
end
end ColomboGeneralK2.Odd
end

set_option autoImplicit true
open ColomboGeneralK2 ColomboGeneralK2.Odd
open MeasureTheory
open scoped BigOperators Pointwise
noncomputable section
namespace ColomboGeneralK2.Odd
theorem _root_.solution (q : Nat) (u x : Real) :
    Integrable (fun b : Real ↦ truncPow q (x - b) * strictStep u b) := by
  rw [show (fun b : Real ↦ truncPow q (x - b) * strictStep u b) =
      Set.indicator (Set.Ioo u x) (fun b : Real ↦ (x - b) ^ q) by
    funext b
    exact rightVolterraKernel_as_indicator q u x b]
  exact (((continuous_const.sub continuous_id).pow q).integrableOn_Icc.mono_set
    Set.Ioo_subset_Icc_self).integrable_indicator measurableSet_Ioo
end ColomboGeneralK2.Odd
