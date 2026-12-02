-- Prove2me | solution 1 for Besicovitch.SixPointPacking.score_pos_of_virtualDiameter_error
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T10:52:15.77702+00:00
-- url     : https://prove2.me/submissions/fe84d372-2bfd-4123-b7cf-9c0a90749ffa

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
theorem _root_.solution (packing : SixPointPacking configuration)
    (packing' : SixPointPacking configuration') {s β lower eta : ℝ} (hs : 0 < s) (hsβ : s < β)
    (hscore : 0 ≤ packing.score s) (hlower_pos : 0 < lower)
    (hlower : lower ≤ packing.virtualDiameter)
    (htotal : packing'.totalRadius = packing.totalRadius)
    (hvirtual : packing'.virtualDiameter ≤ packing.virtualDiameter + eta)
    (herror : s * eta < lower * (β - s)) : 0 < packing'.score β := by
  have hβ : 0 < β := hs.trans hsβ
  have hvisual : 0 < packing.virtualDiameter := hlower_pos.trans_le hlower
  have hbase : packing.virtualDiameter ≤ packing.totalRadius * (2 * s) := by
    rw [score, sub_nonneg] at hscore
    exact (div_le_iff₀ (by positivity : 0 < 2 * s)).1 hscore
  have hgain : lower * (β - s) ≤ packing.virtualDiameter * (β - s) :=
    mul_le_mul_of_nonneg_right hlower (sub_nonneg.mpr hsβ.le)
  have hscaledVirtual := mul_le_mul_of_nonneg_left hvirtual hs.le
  have hscaledBase := mul_le_mul_of_nonneg_left hbase hβ.le
  have hdiameter : packing'.virtualDiameter < packing.totalRadius * (2 * β) := by
    rw [← mul_lt_mul_iff_of_pos_left hs]
    calc
      s * packing'.virtualDiameter ≤ s * (packing.virtualDiameter + eta) := hscaledVirtual
      _ < β * packing.virtualDiameter := by nlinarith
      _ ≤ β * (packing.totalRadius * (2 * s)) := hscaledBase
      _ = s * (packing.totalRadius * (2 * β)) := by ring
  rw [score, htotal, sub_pos]
  exact (div_lt_iff₀ (by positivity : 0 < 2 * β)).2 hdiameter
end Besicovitch.SixPointPacking
