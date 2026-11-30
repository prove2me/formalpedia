-- Prove2me | solution 1 for GlobalTheory.Twist.zcoord_twistZAddIso_hom_app
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T17:05:27.143064+00:00
-- url     : https://prove2.me/submissions/865e0e31-c06f-45ff-aaaa-5e464df1cade

import Mathlib
import Definitions.hex_ef.hex_f1.Def_Development_AbelianVarietyTheory_Definitions_QuasicoherentCohomology_IsQuasicoherentOfLocallyIso
import Definitions.hex_e1.hex_5c.Def_Development_AbelianVarietyTheory_Definitions_QuasicoherentCohomology_TopologicalKrullDimLeOfIrreducibleCloseds
import Definitions.hex_39.hex_d0.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_ExistsSecNonzeroLocusEqOfLbIso
import Definitions.hex_b4.hex_ee.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ThetaUnifAV
import Definitions.hex_c3.hex_d5.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_CocycleIdentityIso
import Definitions.hex_7b.hex_ff.Def_Development_AbelianVarietyTheory_Definitions_QuasicoherentCohomology_PreservesFiniteColimitsTwistFunctor
import Theorems.hex_9a.hex_7c.Thm_GlobalTheory_Twist_coord_twistTwistIso_hom_app
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_41.hex_df.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_one
import Theorems.hex_9a.hex_e7.Thm_ReciprocityTheory_ChartRestriction_G_Semi_LB_res_g_self


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.LB (resG_resG resG_self val_res le_iSup_inf unitMod homOfLinear isoOfLinear toMod
  resG_g_self resG_cocycle)
open GlobalTheory
open GlobalTheory.Twist
variable {X Y : Scheme.{0}} {F G H : X.Modules} {L M N : LB X}
variable {n m m' k k' l : ℤ}
namespace GlobalTheory.Twist
theorem _root_.solution (hL : L.IsLB) (h : n + m = k) {V : X.Opens}
    (s : Γ(twistZ (twistZ F L n) L m, V)) (i : L.ι) :
    zcoord ((twistZAddIso F hL h).hom.app V s) i =
      resM F (le_inf le_rfl inf_le_right) (zcoord (zcoord s i) i) := by
  have l (r : ℤ) : V ⊓ L.U i ≤ (lbZPow L r).U (zidx L r i) := inf_le_right.trans (le_zidx_U r i)
  have hu : V ⊓ L.U i ≤ (lbZPow L k).U (zidx L k i) ⊓ (lbZPow L n).U (zidx L n i) ⊓
      (lbZPow L m).U (zidx L m i) := le_inf (le_inf (l k) (l n)) (l m)
  have e : res hu (tripleUnit (zaddGen L n m k) (zidx L k i) (zidx L n i) (zidx L m i)) = 1 := by
    have hii : V ⊓ L.U i ≤ L.U i ⊓ L.U i := le_inf inf_le_right inf_le_right
    have e₁ : _ = res hii (L.g i i) ^ n * res hii (L.g i i) ^ m :=
      res_zaddGen ((zidx L k i, zidx L n i), zidx L m i) hu hii hii
    rw [Semi.LB.res_g_self hL i, one_zpow, one_zpow, one_mul] at e₁
    exact e₁
  refine (coord_twistTwistIso_hom_app _ _ _ _ (isGen_zaddGen hL h) s (zidx L k i) (zidx L n i)
    (zidx L m i) _ (le_inf (le_inf inf_le_left (l m)) (l n)) hu).trans ?_
  rw [← val_res, e, Units.val_one, one_smul, zcoord, zcoord, coord_resM, resM_resM, resM_resM]
end GlobalTheory.Twist
