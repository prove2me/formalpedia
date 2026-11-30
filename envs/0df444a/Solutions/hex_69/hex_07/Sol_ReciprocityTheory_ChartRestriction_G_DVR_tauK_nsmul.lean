-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.DVR.tauK_nsmul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T07:57:11.171828+00:00
-- url     : https://prove2.me/submissions/7365c400-545b-4dde-bc69-a7d3d14f3057

import Definitions.hex_d9.hex_85.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_PullGenPf
import Definitions.hex_32.hex_09.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_XValuePf
import Theorems.hex_ca.hex_37.Thm_ReciprocityTheory_ChartRestriction_G_DVR_tauK_mul
import Theorems.hex_e0.hex_9a.Thm_ReciprocityTheory_ChartRestriction_G_DVR_cPoint_nsmul
import Theorems.hex_5f.hex_1e.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_cPoint_zero
import Theorems.hex_0f.hex_3c.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_isCub_cubV


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.DVR
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing
open ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
variable {R : Type} [CommRing R] [IsDomain R] {D : DegPre R} {O : Type} [CommRing O] [StarRing O] [Module O D.X]
variable {y : (TK R).left} {J : ((TK R).left ⟶ D.P.A.left) → D.P.L.ι} (hJ : Good D.P.L y J)
include hJ
namespace ReciprocityTheory.ChartRestriction.G.DVR
theorem _root_.solution (hB : D.TauBimult) (a b : D.X) (n : ℕ) :
    val (D.tau (n • a) b) (𝟙 _) y J * cubN (cubV D.cub (T := TK R) y J) n 1 (cP D _ a) (cP D _ b) =
      val (D.tau a b) (𝟙 _) y J ^ n := by
  have C : IsCub (cubV D.cub (T := TK R) y J) := isCub_cubV D.cub hJ
  induction n with
  | zero =>
    have t := tauK_mul hJ hB 0 0 b
    rw [add_zero, cPoint_zero, C.face, _root_.mul_one] at t
    rw [zero_nsmul, pow_zero, mul_eq_left.1 t.symm]; exact _root_.one_mul _
  | succ n ih =>
    have e := tauK_mul hJ hB (n • a) a b
    rw [cPoint_nsmul] at e
    rw [succ_nsmul, cubN, Finset.prod_range_succ, _root_.one_mul, mul_comm (∏ _ ∈ _, _), ← _root_.mul_assoc, e, pow_succ, ← ih,
      cubN, mul_right_comm]
end ReciprocityTheory.ChartRestriction.G.DVR
