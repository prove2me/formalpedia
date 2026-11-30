-- Prove2me | solution 1 for PositivityTheory.Xgn.TestGroupPoint.cubN_mul_of_pow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T17:08:59.423052+00:00
-- url     : https://prove2.me/submissions/009f5a2c-ab8d-4767-9ecd-c681ea719e7f

import Mathlib
import Definitions.hex_72.hex_1c.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_WeilfunCore
import Definitions.hex_24.hex_ad.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_CubNMulOfPow
import Theorems.hex_ff.hex_7f.Thm_PositivityTheory_Xgn_TestGroupPoint_cubN_mul
import Theorems.hex_3c.hex_71.Thm_ReciprocityTheory_ChartRestriction_G_DVR_cubN_mul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.Xgn PositivityTheory.Xgn.TestGroupPoint
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor PositivityTheory.HtPt.Weilfun
variable {A U : Type} [CommGroup A] [CommGroup U] {θ : A → A → A → U}
namespace PositivityTheory.Xgn.TestGroupPoint
theorem _root_.solution (h : IsCub θ) (N M : ℕ) {x : A} (hx : x ^ N = 1) (y : A) :
    cubN θ (N * M) 1 x y = cubN θ N 1 x y ^ M := by
  rw [show N * M = M * N from Nat.mul_comm N M, cubN_mul h M N x y, hx]
  have e : cubN θ M 1 1 y = 1 := by
    unfold cubN
    exact Finset.prod_eq_one fun i _ => by rw [one_pow, _root_.one_mul, h.face]
  rw [e, _root_.one_mul]
end PositivityTheory.Xgn.TestGroupPoint
