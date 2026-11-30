-- Prove2me | solution 1 for UpperTheory.V.UnitaryThreeInertia.Abs.origin_toA
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T15:12:59.187527+00:00
-- url     : https://prove2.me/submissions/7c6414f8-28b1-43a4-ba46-0241816b4d7f

import Definitions.hex_64.hex_4f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebra_Graded
import Definitions.hex_ea.hex_4f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebra_OrbitVanishingLocal
import Definitions.hex_3c.hex_5f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeDeformations_AbsDefs
import Theorems.hex_9b.hex_67.Thm_UpperTheory_V_UnitaryThreeInertia_Abs_weightedSeriesOrigin_apply
import Theorems.hex_85.hex_43.Thm_UpperTheory_V_UnitaryThreeInertia_Abs_coe_toA
import Theorems.hex_d0.hex_69.Thm_P2M_UpperTheory_V_Alg_WPres_origin___2faba994ee10


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPowerSeries UpperTheory.V.Alg
open UpperTheory UpperTheory.V UpperTheory.V.UnitaryThreeInertia UpperTheory.V.UnitaryThreeInertia.Abs
variable {O R : Type} [CommRing O] [CommRing R] [Algebra O R] (W : WPres O ℤ R)
namespace UpperTheory.V.UnitaryThreeInertia.Abs
theorem _root_.solution (h : W.HasOrigin) (f : FA O W.wt) : W.origin h (toA W f : R) = x0 O W.wt f := by
  rw [weightedSeriesOrigin_apply, coe_toA, W.origin_π]
end UpperTheory.V.UnitaryThreeInertia.Abs
