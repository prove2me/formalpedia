-- Prove2me | solution 1 for Besicovitch.SixPointPacking.scaleRadii_score_ge
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T10:54:40.07301+00:00
-- url     : https://prove2.me/submissions/23218035-f672-4d91-962e-4a100da10d0b

module
public import Definitions.hex_e1.hex_25.Def_Besicovitch_SixPoint_Score
public import Definitions.hex_ec.hex_0f.Def_Besicovitch_SixPoint_Scaling
public import Theorems.hex_18.hex_5b.Thm_Besicovitch_SixPointPacking_scaleRadii_totalRadius
public import Theorems.hex_e0.hex_27.Thm_Besicovitch_SixPointPacking_scaleRadii_virtualDiameter_le
public import Theorems.hex_8c.hex_75.Thm_Besicovitch_SixPointPacking_transport_totalRadius
attribute [local simp] Besicovitch.SixPointPacking.transport_totalRadius


attribute [local simp] Besicovitch.SixPointPacking.scaleRadii_totalRadius

set_option autoImplicit false
@[expose] public section
public section
noncomputable section
open scoped BigOperators
open Besicovitch
variable {E : Type*} [PseudoMetricSpace E]
open Besicovitch.SixPointPacking
variable {configuration : SixPointConfiguration E}
namespace Besicovitch.SixPointPacking
theorem _root_.solution (packing : SixPointPacking configuration)
    {s β q lower : ℝ} (hs : 0 < s) (hβ : 0 < β) (hq : 0 ≤ q) (hq1 : q ≤ 1)
    (hgain : s ≤ β * q) (hscore : 0 ≤ packing.score s)
    (hlower : lower ≤ packing.virtualDiameter) :
    lower * (β * q - s) / (2 * s * β) ≤
      (packing.scaleRadii q hq hq1).score β := by
  have hcoefficient : 0 ≤ (β * q - s) / (2 * s * β) := by positivity
  have hbase : packing.virtualDiameter / (2 * s) ≤ packing.totalRadius := by
    simpa only [score, sub_nonneg] using hscore
  have htotal : q * (packing.virtualDiameter / (2 * s)) ≤
      q * packing.totalRadius := mul_le_mul_of_nonneg_left hbase hq
  have hdiameter :
      (packing.scaleRadii q hq hq1).virtualDiameter / (2 * β) ≤
        packing.virtualDiameter / (2 * β) := by
    exact div_le_div_of_nonneg_right
      (packing.scaleRadii_virtualDiameter_le q hq hq1) (by positivity)
  calc
    lower * (β * q - s) / (2 * s * β) =
        lower * ((β * q - s) / (2 * s * β)) := by ring
    _ ≤ packing.virtualDiameter * ((β * q - s) / (2 * s * β)) :=
      mul_le_mul_of_nonneg_right hlower hcoefficient
    _ = q * (packing.virtualDiameter / (2 * s)) -
        packing.virtualDiameter / (2 * β) := by field_simp
    _ ≤ q * packing.totalRadius -
        (packing.scaleRadii q hq hq1).virtualDiameter / (2 * β) :=
      sub_le_sub htotal hdiameter
    _ = (packing.scaleRadii q hq hq1).score β := by
      rw [score, scaleRadii_totalRadius]
end Besicovitch.SixPointPacking
