-- Prove2me | solution 1 for ShiftExample.norm_Phi_eq_one
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T20:17:39.632135+00:00
-- url     : https://prove2.me/submissions/58e239ca-9cc3-4157-9e19-9eebe2a9357e

module
public import Definitions.hex_65.hex_6f.Def_ALCS_Definitions
public import Mathlib.MeasureTheory.Function.LpSpace.Complete
public import Mathlib.MeasureTheory.Function.LpSpace.ContinuousCompMeasurePreserving
public import Mathlib.MeasureTheory.Function.LpSpace.Indicator
public import Mathlib.MeasureTheory.Measure.Haar.Unique
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.RegularityCompacts
public import Definitions.hex_96.hex_0d.Def_ALCS_Examples_FinitePNotZeroClass
public import Theorems.hex_d1.hex_23.Thm_ShiftExample_norm_inputPhi_le
public import Theorems.hex_52.hex_dd.Thm_ShiftExample_one_le_norm_inputPhi

set_option autoImplicit true
@[expose] public section
public section
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
open ShiftExample
variable {p : ℝ≥0∞} [Fact (1 ≤ p)]
variable {φ : ℝ → ℝ} {A : Set ℝ}
namespace ShiftExample
theorem _root_.solution (hp : p ≠ ∞) {t : ℝ} (ht : 0 < t) : ‖(shiftSystem hp).Φ t‖ = 1 :=
  le_antisymm (norm_inputPhi_le t) (one_le_norm_inputPhi hp ht)
end ShiftExample
