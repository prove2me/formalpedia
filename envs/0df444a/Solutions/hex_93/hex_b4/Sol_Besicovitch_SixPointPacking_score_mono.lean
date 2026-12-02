-- Prove2me | solution 1 for Besicovitch.SixPointPacking.score_mono
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T10:56:35.424171+00:00
-- url     : https://prove2.me/submissions/e3678add-50e8-4721-b05f-c7ffc215abcd

module
public import Definitions.hex_4c.hex_76.Def_Besicovitch_SixPoint_Packing
public import Definitions.hex_e1.hex_25.Def_Besicovitch_SixPoint_Score
public import Theorems.hex_66.hex_94.Thm_Besicovitch_SixPointPacking_score_eq_add_gain
public import Theorems.hex_f9.hex_ec.Thm_Besicovitch_SixPointPacking_virtualDiameter_nonneg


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
    (hsβ : s < β) : packing.score s ≤ packing.score β := by
  rw [packing.score_eq_add_gain hs hsβ]
  exact le_add_of_nonneg_right <| div_nonneg
    (mul_nonneg packing.virtualDiameter_nonneg (sub_nonneg.mpr hsβ.le))
    (mul_nonneg (mul_nonneg (by norm_num) hs.le) (hs.trans hsβ).le)
end Besicovitch.SixPointPacking
