-- Prove2me | solution 1 for GlobalTheory.Twist.twistZZeroIso_hom_mulSecOfEq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T02:24:48.799969+00:00
-- url     : https://prove2.me/submissions/0e74afbd-b709-4a2b-b0f1-6d40a980546a

import Mathlib
import Definitions.hex_ef.hex_f1.Def_Development_AbelianVarietyTheory_Definitions_QuasicoherentCohomology_IsQuasicoherentOfLocallyIso
import Definitions.hex_e1.hex_5c.Def_Development_AbelianVarietyTheory_Definitions_QuasicoherentCohomology_TopologicalKrullDimLeOfIrreducibleCloseds
import Definitions.hex_39.hex_d0.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_ExistsSecNonzeroLocusEqOfLbIso
import Definitions.hex_b4.hex_ee.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ThetaUnifAV
import Definitions.hex_c3.hex_d5.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_CocycleIdentityIso
import Definitions.hex_7b.hex_ff.Def_Development_AbelianVarietyTheory_Definitions_QuasicoherentCohomology_PreservesFiniteColimitsTwistFunctor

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
theorem _root_.solution (hL : L.IsLB) (σ : LB.Sec (lbZPow L m)) (h : 0 + m = m) :
    (twistZZeroIso F hL).hom ≫ mulSecOfEq F σ h = secHom F σ :=
  zhom_ext fun V t i => by
    change zcoord ((mulSecOfEq F σ h).app V ((twistZZeroIso F hL).hom.app V t)) i = _
    rw [zcoord_mulSecOfEq_app, zcoord_twistZZeroIso_hom_app, zcoord, coord_secHom_app, resM_smul,
      resM_resM, zfun, resG_resG, resG_resG]
end GlobalTheory.Twist
