-- Prove2me | solution 1 for UpperTheory.V.UnitaryThreeInertia.Abs.mem_Fgr
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T13:27:37.837105+00:00
-- url     : https://prove2.me/submissions/1d7f7b17-da98-4fc9-9476-5d00fc949930

import Definitions.hex_64.hex_4f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebra_Graded
import Definitions.hex_ea.hex_4f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebra_OrbitVanishingLocal
import Definitions.hex_3c.hex_5f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeDeformations_AbsDefs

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
theorem _root_.solution {j : ℤ} {f : FA O wt} : f ∈ Fgr O wt j ↔ ser f ∈ wtPart O wt j := by
  rw [← free_part]; rfl
end UpperTheory.V.UnitaryThreeInertia.Abs
