-- Prove2me | solution 1 for GlobalTheory.Twist.coord_isoOfGen_inv_app
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T18:22:27.295321+00:00
-- url     : https://prove2.me/submissions/40d1f39d-332c-4a8a-9e07-30a7e4633bab

import Mathlib
import Definitions.hex_ef.hex_f1.Def_Development_AbelianVarietyTheory_Definitions_QuasicoherentCohomology_IsQuasicoherentOfLocallyIso
import Definitions.hex_e1.hex_5c.Def_Development_AbelianVarietyTheory_Definitions_QuasicoherentCohomology_TopologicalKrullDimLeOfIrreducibleCloseds
import Definitions.hex_39.hex_d0.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_ExistsSecNonzeroLocusEqOfLbIso
import Definitions.hex_b4.hex_ee.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ThetaUnifAV
import Definitions.hex_c3.hex_d5.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_CocycleIdentityIso
import Definitions.hex_7b.hex_ff.Def_Development_AbelianVarietyTheory_Definitions_QuasicoherentCohomology_PreservesFiniteColimitsTwistFunctor
import Theorems.hex_89.hex_39.Thm_GlobalTheory_Twist_coord_isoOfGen_hom_app
import Theorems.hex_b6.hex_d3.Thm_GlobalTheory_LB_coord_isoOfGen_hom_app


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
theorem _root_.solution (hL : L.IsLB) (hM : M.IsLB) (w : LB.Iso L M) (hw : w.IsGen)
    {V : X.Opens} (t : Γ(twist F M, V)) (p : M.ι) (q : L.ι) {W : X.Opens}
    (hp : W ≤ V ⊓ M.U p) (hq : W ≤ V ⊓ L.U q) (h : W ≤ M.U p ⊓ L.U q) :
    resM F hq (coord ((isoOfGen F hL hM w hw).inv.app V t) q) =
      (((res h (isoUnit w p q))⁻¹ : Γ(X, W)ˣ) : Γ(X, W)) • resM F hp (coord t p) := by
  have e : (isoOfGen F hL hM w hw).hom.app V ((isoOfGen F hL hM w hw).inv.app V t) = t :=
    congrArg (fun φ => Scheme.Modules.Hom.app φ V t) (isoOfGen F hL hM w hw).inv_hom_id
  have := coord_isoOfGen_hom_app hL hM w hw ((isoOfGen F hL hM w hw).inv.app V t) p q hp hq h
  rw [e] at this
  rw [this, ← val_res, smul_smul, Units.inv_mul, one_smul]
end GlobalTheory.Twist
