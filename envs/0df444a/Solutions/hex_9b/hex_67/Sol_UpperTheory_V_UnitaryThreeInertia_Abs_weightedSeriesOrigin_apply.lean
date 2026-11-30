-- Prove2me | solution 1 for UpperTheory.V.UnitaryThreeInertia.Abs.weightedSeriesOrigin_apply
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T13:27:50.016143+00:00
-- url     : https://prove2.me/submissions/229f6e7d-9abe-4739-b748-6fdf1e3c6167

import Definitions.hex_64.hex_4f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebra_Graded
import Definitions.hex_ea.hex_4f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebra_OrbitVanishingLocal
import Definitions.hex_3c.hex_5f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeDeformations_AbsDefs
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
variable (O : Type) [CommRing O] {σ : Type} [Fintype σ] (wt : σ → ℤ)
variable {O wt}
namespace UpperTheory.V.UnitaryThreeInertia.Abs
theorem _root_.solution (f : FA O wt) : x0 O wt f = constantCoeff (ser f) :=
  (WPres.free O wt).origin_π (freeOrigin O wt) f.1
end UpperTheory.V.UnitaryThreeInertia.Abs
