-- Prove2me | solution 1 for Besicovitch.fourChildrenPacking_score_nonnegative
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T10:57:13.623263+00:00
-- url     : https://prove2.me/submissions/353cc950-a7cb-4c78-a42b-0bf742dd4b92

module
public import Definitions.hex_4c.hex_76.Def_Besicovitch_SixPoint_Packing
public import Definitions.hex_42.hex_9e.Def_Besicovitch_SixPoint_FourChildren
public import Theorems.hex_f9.hex_04.Thm_Besicovitch_fourChildrenPacking_totalRadius
public import Theorems.hex_e6.hex_42.Thm_Besicovitch_fourChildrenPacking_virtualDiameter

set_option autoImplicit false
@[expose] public section
public section
noncomputable section
open Besicovitch
variable {E : Type*} [PseudoMetricSpace E]
namespace Besicovitch
theorem _root_.solution
    (configuration : SixPointConfiguration E) {c L M x y : ℝ}
    (hLdist : dist (configuration .red .left) (configuration .red .right) = L)
    (hMdist : dist (configuration .blue .left) (configuration .blue .right) = M)
    (hL : 1 ≤ L) (hx_lower : L - 1 ≤ x) (hx_upper : x ≤ 1)
    (hM : 1 ≤ M) (hy_lower : M - 1 ≤ y) (hy_upper : y ≤ 1)
    (hc : 0 < c)
    (hdiameter : fourChildrenSplitDiameter L M x y
      (dist (configuration .red .left) (configuration .blue .left))
      (dist (configuration .red .left) (configuration .blue .right))
      (dist (configuration .red .right) (configuration .blue .left))
      (dist (configuration .red .right) (configuration .blue .right)) ≤ c * (L + M)) :
    0 ≤ (fourChildrenPacking configuration hLdist hMdist hL hx_lower hx_upper hM
      hy_lower hy_upper).score (c / 2) := by
  rw [SixPointPacking.score,
    fourChildrenPacking_totalRadius configuration hLdist hMdist hL hx_lower hx_upper hM
      hy_lower hy_upper,
    fourChildrenPacking_virtualDiameter configuration hLdist hMdist hL hx_lower hx_upper hM
      hy_lower hy_upper,
    show 2 * (c / 2) = c by ring]
  exact sub_nonneg.mpr ((div_le_iff₀ hc).2 (by simpa [mul_comm] using hdiameter))
end Besicovitch
