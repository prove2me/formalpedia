-- Prove2me | solution 1 for ColomboGeneralK2.Odd.FanMinorWindow.seamSliding_eq_common_mul_slidingRoot
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T01:31:33.612228+00:00
-- url     : https://prove2.me/submissions/945195bf-90a2-4932-b466-19c617b3027a

import Definitions.hex_dd.hex_c2.Def_ColomboGeneralK2_OddTwoFanKnotOrder
import Definitions.hex_be.hex_33.Def_ColomboGeneralK2_OddTwoFanWindows
import Definitions.hex_b9.hex_e3.Def_ColomboGeneralK2_OddSlidingRootBasis
import Definitions.hex_4f.hex_eb.Def_ColomboGeneralK2_OddTwoFanSmallSeam
import Theorems.hex_36.hex_15.Thm_ColomboGeneralK2_Odd_FanMinorWindow_seamSliding_eq_prod_Ico
import Theorems.hex_9f.hex_d6.Thm_ColomboGeneralK2_Odd_FanMinorWindow_seamCommon_eq_rootInterval
import Theorems.hex_fd.hex_89.Thm_ColomboGeneralK2_Odd_FanMinorWindow_eval_slidingRoot_eq_rootIntervals

set_option autoImplicit true
open scoped BigOperators
open Finset Matrix Polynomial
open ColomboGeneralK2 ColomboGeneralK2.Odd
noncomputable section
open ColomboGeneralK2.Odd.FanMinorWindow
variable {m : Nat} {D : TwoFanData m}
namespace ColomboGeneralK2.Odd.FanMinorWindow
theorem _root_.solution (W : FanMinorWindow D)
    (hq0 : 0 < W.q) (hq : W.q ≤ m - 1) (v : Fin W.q) (y : ℝ) :
    W.seamSliding v y = W.seamCommon hq0 y *
      (OddSlidingRootBasis.slidingRoot W.q W.seamA W.seamB v).eval y := by
  rw [W.seamSliding_eq_prod_Ico, W.seamCommon_eq_rootInterval hq0,
    W.eval_slidingRoot_eq_rootIntervals]
  have hvq : (v : Nat) + 1 ≤ W.q := by omega
  have hqm : W.q ≤ m - 1 := hq
  have hmmv : m - 1 ≤ m - 1 + (v : Nat) := by omega
  have hfirst := Finset.prod_Ico_consecutive (fun k ↦ y - W.seamKnot k) hvq hqm
  have hsecond := Finset.prod_Ico_consecutive (fun k ↦ y - W.seamKnot k)
    (show (v : Nat) + 1 ≤ m - 1 by omega) hmmv
  calc
    (∏ k ∈ Ico ((v : Nat) + 1) ((v : Nat) + 1 + (m - 2)),
        (y - W.seamKnot k)) =
        ∏ k ∈ Ico ((v : Nat) + 1) (m - 1 + (v : Nat)),
          (y - W.seamKnot k) := by
          congr 2
          have hm := D.hm
          omega
    _ = (∏ k ∈ Ico ((v : Nat) + 1) (m - 1),
          (y - W.seamKnot k)) *
          ∏ k ∈ Ico (m - 1) (m - 1 + (v : Nat)),
            (y - W.seamKnot k) := hsecond.symm
    _ = ((∏ k ∈ Ico ((v : Nat) + 1) W.q, (y - W.seamKnot k)) *
          ∏ k ∈ Ico W.q (m - 1), (y - W.seamKnot k)) *
          ∏ k ∈ Ico (m - 1) (m - 1 + (v : Nat)),
            (y - W.seamKnot k) := by rw [hfirst]
    _ = (∏ k ∈ Ico W.q (m - 1), (y - W.seamKnot k)) *
        ((∏ k ∈ Ico (m - 1) (m - 1 + (v : Nat)),
            (y - W.seamKnot k)) *
          ∏ k ∈ Ico ((v : Nat) + 1) W.q, (y - W.seamKnot k)) := by
          ring
end ColomboGeneralK2.Odd.FanMinorWindow
