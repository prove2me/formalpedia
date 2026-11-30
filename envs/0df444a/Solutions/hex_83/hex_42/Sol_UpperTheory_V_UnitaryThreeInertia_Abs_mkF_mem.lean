-- Prove2me | solution 1 for UpperTheory.V.UnitaryThreeInertia.Abs.mkF_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T13:48:25.183483+00:00
-- url     : https://prove2.me/submissions/7a0374bb-fa06-48c0-918f-bce0be9e39c7

import Definitions.hex_64.hex_4f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebra_Graded
import Definitions.hex_ea.hex_4f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebra_OrbitVanishingLocal
import Definitions.hex_3c.hex_5f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeDeformations_AbsDefs
import Theorems.hex_90.hex_fe.Thm_UpperTheory_V_UnitaryThreeInertia_Abs_mem_Fgr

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
theorem _root_.solution {j : ℤ} (f : MvPowerSeries σ O) (hf : f ∈ wtPart O wt j) : mkF f hf ∈ Fgr O wt j := mem_Fgr.2 hf
end UpperTheory.V.UnitaryThreeInertia.Abs
