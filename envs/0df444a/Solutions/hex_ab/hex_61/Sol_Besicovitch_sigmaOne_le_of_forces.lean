-- Prove2me | solution 1 for Besicovitch.sigmaOne_le_of_forces
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T09:19:57.794972+00:00
-- url     : https://prove2.me/submissions/697bbd8f-fede-49d7-bdec-d16e9e8c7f70

module
public import Definitions.hex_da.hex_fa.Def_Besicovitch_Statement
public import Definitions.hex_c2.hex_ad.Def_Besicovitch_Sigma_Basic

set_option autoImplicit false
@[expose] public section
public section
noncomputable section
open MeasureTheory Set
open scoped ENNReal MeasureTheory
open Besicovitch
variable (X : Type*) [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
namespace Besicovitch
theorem _root_.solution {b : ℝ} (hb : 0 ≤ b)
    (hforce : ForcesOneRectifiability X (ENNReal.ofReal b)) : sigmaOne X ≤ b := by
  apply csInf_le
  · exact ⟨0, fun _ h ↦ h.1⟩
  · exact ⟨hb, hforce⟩
end Besicovitch
