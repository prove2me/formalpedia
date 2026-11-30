-- Prove2me | solution 1 for ColomboGeneralK2.Odd.FanMinorWindow.seamKnot_slide
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T00:42:08.595164+00:00
-- url     : https://prove2.me/submissions/566df024-6549-4a60-aa1f-46e941ac2495

import Definitions.hex_dd.hex_c2.Def_ColomboGeneralK2_OddTwoFanKnotOrder
import Definitions.hex_be.hex_33.Def_ColomboGeneralK2_OddTwoFanWindows
import Definitions.hex_b9.hex_e3.Def_ColomboGeneralK2_OddSlidingRootBasis
import Definitions.hex_4f.hex_eb.Def_ColomboGeneralK2_OddTwoFanSmallSeam

set_option autoImplicit true
open scoped BigOperators
open Finset Matrix Polynomial
open ColomboGeneralK2 ColomboGeneralK2.Odd
noncomputable section
open ColomboGeneralK2.Odd.FanMinorWindow
variable {m : Nat} {D : TwoFanData m}
namespace ColomboGeneralK2.Odd.FanMinorWindow
theorem _root_.solution (W : FanMinorWindow D) (v : Fin W.q)
    (h : Fin (m - 2)) :
    W.seamKnot ((v : Nat) + (h : Nat) + 1) =
      D.openKnot (D.slideIndex (W.fanRows v) h) := by
  unfold seamKnot
  have hv := v.isLt
  have hh := h.isLt
  have hrows := W.rows_le
  have hm := D.hm
  change (v : Nat) < W.ell + W.b at hv
  change W.rho + (W.ell + W.b) ≤ 3 * m - 1 at hrows
  rw [dif_pos (by
    omega)]
  congr 1
  apply Fin.ext
  change W.rho + ((v : Nat) + (h : Nat) + 1) =
    W.rho + (v : Nat) + (h : Nat) + 1
  omega
end ColomboGeneralK2.Odd.FanMinorWindow
