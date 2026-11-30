-- Prove2me | solution 1 for GlobalTheory.Twist.stalkEquiv_germ
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T03:31:03.160805+00:00
-- url     : https://prove2.me/submissions/53d8f2ef-0ab1-465d-b8af-1d49df54f083

import Mathlib
import Definitions.hex_ef.hex_f1.Def_Development_AbelianVarietyTheory_Definitions_QuasicoherentCohomology_IsQuasicoherentOfLocallyIso
import Definitions.hex_e1.hex_5c.Def_Development_AbelianVarietyTheory_Definitions_QuasicoherentCohomology_TopologicalKrullDimLeOfIrreducibleCloseds
import Definitions.hex_39.hex_d0.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_ExistsSecNonzeroLocusEqOfLbIso
import Definitions.hex_b4.hex_ee.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ThetaUnifAV
import Definitions.hex_c3.hex_d5.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_CocycleIdentityIso
import Definitions.hex_7b.hex_ff.Def_Development_AbelianVarietyTheory_Definitions_QuasicoherentCohomology_PreservesFiniteColimitsTwistFunctor
import Theorems.hex_48.hex_e5.Thm_GlobalTheory_LB_chartEquiv_apply
import Theorems.hex_85.hex_b4.Thm_GlobalTheory_Twist_stalkEquivOfLinear_germ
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
theorem _root_.solution (hL : L.IsLB) (i : L.ι) {x : X} (hx : x ∈ L.U i) {V : X.Opens}
    (hxV : x ∈ V) (s : Γ(twist F L, V)) :
    stalkEquiv F hL i hx ((twist F L).presheaf.germ V x hxV s) =
      F.presheaf.germ (V ⊓ L.U i) x ⟨hxV, hx⟩ (coord s i) := by
  have hx' : x ∈ V ⊓ L.U i := ⟨hxV, hx⟩
  rw [← germ_resM (inf_le_left : V ⊓ L.U i ≤ V) hx']
  refine (stalkEquivOfLinear_germ _ _ hx inf_le_right hx' _).trans ?_
  rw [chartEquiv_apply, coord_resM, resM_resM, resM_self]
end GlobalTheory.Twist
