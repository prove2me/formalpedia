-- Prove2me | solution 1 for GlobalTheory.Twist.homOfSec_comp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T18:21:56.482211+00:00
-- url     : https://prove2.me/submissions/9386660b-cced-404c-a76b-add434528814

import Mathlib
import Definitions.hex_ef.hex_f1.Def_Development_AbelianVarietyTheory_Definitions_QuasicoherentCohomology_IsQuasicoherentOfLocallyIso
import Definitions.hex_e1.hex_5c.Def_Development_AbelianVarietyTheory_Definitions_QuasicoherentCohomology_TopologicalKrullDimLeOfIrreducibleCloseds
import Definitions.hex_39.hex_d0.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_ExistsSecNonzeroLocusEqOfLbIso
import Definitions.hex_b4.hex_ee.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ThetaUnifAV
import Definitions.hex_c3.hex_d5.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_CocycleIdentityIso
import Definitions.hex_7b.hex_ff.Def_Development_AbelianVarietyTheory_Definitions_QuasicoherentCohomology_PreservesFiniteColimitsTwistFunctor
import Theorems.hex_86.hex_f3.Thm_GlobalTheory_Twist_coord_homOfSec_app
import Theorems.hex_13.hex_5f.Thm_GlobalTheory_Twist_eq_homOfSec
import Theorems.hex_da.hex_47.Thm_GlobalTheory_LB_coord_homOfSec_app
import Theorems.hex_94.hex_30.Thm_GlobalTheory_Twist_sec_ext_of_cover
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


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
namespace GlobalTheory.Twist
theorem _root_.solution (hL : L.IsLB) (hM : M.IsLB) (hN : N.IsLB) (w : LB.Sec (LB.div M L))
    (v : LB.Sec (LB.div N M)) (u : LB.Sec (LB.div N L))
    (h : ∀ (r : N.ι) (p : M.ι) (q : L.ι),
      resG X (inf_le_left : N.U r ⊓ L.U q ⊓ M.U p ≤ N.U r ⊓ L.U q) (LB.homCoord u r q) =
        resG X (inf_le_inf_right _ inf_le_left) (LB.homCoord v r p) *
          resG X (le_inf inf_le_right (inf_le_left.trans inf_le_right)) (LB.homCoord w p q)) :
    homOfSec F hL hM w ≫ homOfSec F hM hN v = homOfSec F hL hN u :=
  eq_homOfSec hL hN u _ fun V s r q => by
    refine sec_ext_of_cover (fun p => V ⊓ N.U r ⊓ L.U q ⊓ M.U p) (fun _ => inf_le_left)
      (le_iSup_inf hM.cover _) fun p => ?_
    have l : V ⊓ N.U r ⊓ L.U q ⊓ M.U p ≤ N.U r ⊓ L.U q ⊓ M.U p :=
      inf_le_inf_right _ (inf_le_inf_right _ inf_le_right)
    have lp : V ⊓ N.U r ⊓ L.U q ⊓ M.U p ≤ V ⊓ M.U p :=
      inf_le_inf_right _ (inf_le_left.trans inf_le_left)
    have lq : V ⊓ N.U r ⊓ L.U q ⊓ M.U p ≤ V ⊓ L.U q :=
      inf_le_left.trans (inf_le_inf_right _ inf_le_left)
    have e := congrArg (resG X l) (h r p q)
    rw [map_mul, resG_resG, resG_resG, resG_resG] at e
    rw [resM_smul, resM_resM, resM_resM, resG_resG, e, mul_smul,
      ← coord_homOfSec_app hL hM w s p q lp lq]
    exact coord_homOfSec_app hM hN v _ r p _ lp _
end GlobalTheory.Twist
