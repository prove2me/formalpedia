-- Prove2me | solution 1 for PositivityTheory.Xgn.TestGroupPoint.cubN_add
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T00:15:47.222396+00:00
-- url     : https://prove2.me/submissions/d0e84a70-ab9e-487c-a41c-41345a05d65d

import Mathlib
import Definitions.hex_72.hex_1c.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_WeilfunCore
import Definitions.hex_24.hex_ad.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_CubNMulOfPow
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
noncomputable section
namespace PositivityTheory.Xgn.TestGroupPoint
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor PositivityTheory.HtPt.Weilfun
section Alg
variable {A U : Type} [CommGroup A] [CommGroup U] {θ : A → A → A → U}
private theorem cubN_succ_chow_mahler_families (k : ℕ) (a m x : A) :
    cubN θ (k + 1) a m x = cubN θ k a m x * θ (a * m ^ k) m x := by
  simp only [cubN, Finset.prod_range_succ]
end Alg
attribute [local instance] Over.cartesianMonoidalCategory
variable {S : Scheme.{0}} {G : Over S} [GrpObj G] [IsCommMonObj G] {L : RigLB G}
end PositivityTheory.Xgn.TestGroupPoint
end
end

set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.Xgn PositivityTheory.Xgn.TestGroupPoint
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor PositivityTheory.HtPt.Weilfun
variable {A U : Type} [CommGroup A] [CommGroup U] {θ : A → A → A → U}
namespace PositivityTheory.Xgn.TestGroupPoint
theorem _root_.solution (h : IsCub θ) (a b : ℕ) (y x : A) :
    cubN θ (a + b) 1 y x = cubN θ a 1 y x * (θ (y ^ a) (y ^ b) x * cubN θ b 1 y x) := by
  induction b with
  | zero =>
    have e : θ (y ^ a) 1 x = 1 := by rw [h.s01, h.face]
    simp [cubN, e]
  | succ b ih =>
    rw [← Nat.add_assoc, cubN_succ_chow_mahler_families (a + b), cubN_succ_chow_mahler_families b, ih, _root_.one_mul, _root_.one_mul]
    have c := h.coc (y ^ a) (y ^ b) y x
    rw [← pow_add, ← pow_succ] at c
    calc cubN θ a 1 y x * (θ (y ^ a) (y ^ b) x * cubN θ b 1 y x) * θ (y ^ (a + b)) y x
        = cubN θ a 1 y x * cubN θ b 1 y x * (θ (y ^ (a + b)) y x * θ (y ^ a) (y ^ b) x) := by ac_rfl
      _ = cubN θ a 1 y x * cubN θ b 1 y x * (θ (y ^ a) (y ^ (b + 1)) x * θ (y ^ b) y x) := by rw [c]
      _ = _ := by ac_rfl
end PositivityTheory.Xgn.TestGroupPoint
