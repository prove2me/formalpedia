-- Prove2me | solution 1 for Besicovitch.SixPointPacking.score_eq_add_gain
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T10:52:09.165659+00:00
-- url     : https://prove2.me/submissions/eba5d629-5b0b-4f24-be84-d832ff9d564d

module
public import Definitions.hex_4c.hex_76.Def_Besicovitch_SixPoint_Packing
public import Definitions.hex_e1.hex_25.Def_Besicovitch_SixPoint_Score

set_option autoImplicit false
@[expose] public section
public section
noncomputable section
open Besicovitch
variable {E : Type*} [PseudoMetricSpace E]
open Besicovitch.SixPointPacking
variable {configuration configuration' : SixPointConfiguration E}
namespace Besicovitch.SixPointPacking
theorem _root_.solution (packing : SixPointPacking configuration) {s β : ℝ} (hs : 0 < s)
    (hsβ : s < β) :
    packing.score β = packing.score s + packing.virtualDiameter * (β - s) / (2 * s * β) := by
  have hs0 : s ≠ 0 := ne_of_gt hs
  have hβ0 : β ≠ 0 := ne_of_gt (hs.trans hsβ)
  simp only [score]
  field_simp
  ring
end Besicovitch.SixPointPacking
