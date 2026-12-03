-- Prove2me | solution 1 for GlobalTheory.Twist.coord_pullbackHom_app_unit
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T05:31:03.760316+00:00
-- url     : https://prove2.me/submissions/ece1e95e-ba42-4517-8a7d-315e8f21d814

import Mathlib
import Definitions.hex_ef.hex_f1.Def_Development_AbelianVarietyTheory_Definitions_QuasicoherentCohomology_IsQuasicoherentOfLocallyIso
import Definitions.hex_e1.hex_5c.Def_Development_AbelianVarietyTheory_Definitions_QuasicoherentCohomology_TopologicalKrullDimLeOfIrreducibleCloseds
import Definitions.hex_39.hex_d0.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_ExistsSecNonzeroLocusEqOfLbIso
import Definitions.hex_b4.hex_ee.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ThetaUnifAV
import Definitions.hex_c3.hex_d5.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_CocycleIdentityIso
import Definitions.hex_7b.hex_ff.Def_Development_AbelianVarietyTheory_Definitions_QuasicoherentCohomology_PreservesFiniteColimitsTwistFunctor
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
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
variable (f : Y ⟶ X)
namespace GlobalTheory.Twist
theorem _root_.solution {V : X.Opens} (s : Γ(twist F L, V)) (j : (L.pull f).ι) :
    coord ((pullbackHom F L f).app (f ⁻¹ᵁ V)
      (((Scheme.Modules.pullbackPushforwardAdjunction f).unit.app (twist F L)).app V s)) j =
    resM ((Scheme.Modules.pullback f).obj F) (LB.pull_inf_le f V j)
      (((Scheme.Modules.pullbackPushforwardAdjunction f).unit.app F).app _
        (coord s (j PUnit.unit))) := by
  have e : (Scheme.Modules.pullbackPushforwardAdjunction f).unit.app (twist F L) ≫
      (Scheme.Modules.pushforward f).map (pullbackHom F L f) =
        map L ((Scheme.Modules.pullbackPushforwardAdjunction f).unit.app F) ≫
          (projIso L f _).inv :=
    ((Scheme.Modules.pullbackPushforwardAdjunction f).homEquiv_unit _ _ _).symm.trans
      (Equiv.apply_symm_apply _ _)
  exact congrArg (fun φ => coord (F := (Scheme.Modules.pullback f).obj F) (V := f ⁻¹ᵁ V)
    (Scheme.Modules.Hom.app φ V s) j) e
end GlobalTheory.Twist
