-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.Geo.Tor.exists_symLift_odd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T15:00:31.722442+00:00
-- url     : https://prove2.me/submissions/a8cad41f-52e8-401b-acf8-0d6e0dae2eb4

import Definitions.hex_44.hex_98.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ExistsPullSnd
import Definitions.hex_68.hex_95.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ExistsSymLiftCore
import Theorems.hex_b3.hex_e1.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_GV_mul
import Theorems.hex_5a.hex_cf.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_GV_inv
import Theorems.hex_75.hex_2d.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_GV_pow
import Theorems.hex_da.hex_61.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_symLift_core
import Theorems.hex_dd.hex_3d.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_GenOf_congr
import Theorems.hex_98.hex_25.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_GenOf_inv
import Theorems.hex_7e.hex_25.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_GenOf_mul
import Theorems.hex_41.hex_32.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_GenOf_pow
import Theorems.hex_dc.hex_82.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGeo_mul
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_6b.hex_ac.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_Th_Sym_mul
import Theorems.hex_92.hex_66.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_genOf_cubN
import Theorems.hex_42.hex_3e.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_genOf_pow__423ee7
import Theorems.hex_38.hex_f7.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_genOf_rig


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.DVR
variable {S : Scheme.{0}} {A : Over S} [GrpObj A] [IsCommMonObj A] {L : RigLB A} (c : CubicalStr A L) (hG : GlobalFnsSt)
  (hA : IsAbelianScheme A)
include c hG hA
namespace ReciprocityTheory.ChartRestriction.G.Geo.Tor
theorem _root_.solution (hs : L.IsSymmetric) {T : Over S} (x : T ⟶ A) {k n : ℕ} {k' : ℤ} (hk : k' = k) (hko : Odd k) (hn : Odd n)
    (hxk : x ^ k = 1) (hxn : x ^ n = 1) : ∃ W : ThetaGrp A L.L k' T, SymLift A L.L k' n x W :=
  exists_symLift_core c hG hA hs x hk hn hxk hxn fun y yk => by
    obtain ⟨j, rfl⟩ := hko
    refine (((genOf_pow c hs y (2 * j + 1)).mul (((genOf_cubN c y y (2 * j + 1)).mul ((genOf_pow c hs y 2).pow (2 * j + 1)).inv).pow j)).mul
      ((genOf_rig T).pow (1 + j * (2 * j + 1)))).congr fun U _ h => ?_
    rw [yk, _root_.one_mul y, pow_two y]
    apply Additive.ofMul.injective
    simp only [ofMul_mul, ofMul_inv, ofMul_pow]
    module
end ReciprocityTheory.ChartRestriction.G.Geo.Tor
