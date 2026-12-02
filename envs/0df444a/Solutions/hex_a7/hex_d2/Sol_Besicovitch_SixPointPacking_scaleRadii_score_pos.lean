-- Prove2me | solution 1 for Besicovitch.SixPointPacking.scaleRadii_score_pos
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T10:56:38.973167+00:00
-- url     : https://prove2.me/submissions/b33220f2-0b73-44c9-8912-46f283435daa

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
    {s β q lower : ℝ} (hs : 0 < s) (hβ : 0 < β) (hq : 0 < q) (hq1 : q ≤ 1)
    (hgain : s < β * q) (hscore : 0 ≤ packing.score s)
    (hlower : lower ≤ packing.virtualDiameter) (hlower_pos : 0 < lower) :
    0 < (packing.scaleRadii q hq.le hq1).score β := by
  have hdiameter_pos : 0 < packing.virtualDiameter := hlower_pos.trans_le hlower
  have hbase : packing.virtualDiameter ≤ packing.totalRadius * (2 * s) := by
    rw [score, sub_nonneg] at hscore
    exact (div_le_iff₀ (by positivity : 0 < 2 * s)).1 hscore
  have htotal_pos : 0 < packing.totalRadius := by
    nlinarith
  have hstrict : packing.virtualDiameter < q * packing.totalRadius * (2 * β) := by
    calc
      packing.virtualDiameter ≤ packing.totalRadius * (2 * s) := hbase
      _ < q * packing.totalRadius * (2 * β) := by nlinarith
  rw [score, scaleRadii_totalRadius, sub_pos]
  apply (div_lt_iff₀ (by positivity : 0 < 2 * β)).2
  exact (packing.scaleRadii_virtualDiameter_le q hq.le hq1).trans_lt hstrict
end Besicovitch.SixPointPacking
