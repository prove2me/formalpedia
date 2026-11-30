-- Prove2me | solution 1 for UpperTheory.V.UnitaryThreeInertia.TorStep.grMat_tor
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T15:13:03.223826+00:00
-- url     : https://prove2.me/submissions/82ab7544-bf85-4bd4-a2c4-ac3ee6546f82

import Definitions.hex_fb.hex_0e.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeDeformations_IsCharZeroPt
import Definitions.hex_bd.hex_4b.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeDeformations_TorStep
import Theorems.hex_b1.hex_ed.Thm_UpperTheory_V_UnitaryThreeInertia_TorStep_grMat_diagonal

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix IsLocalRing ReciprocityTheory.Gal UpperTheory.V.U3 UpperTheory.V.Alg UpperTheory.V.UnitaryThreeInertia
open UpperTheory UpperTheory.V UpperTheory.V.UnitaryThreeInertia UpperTheory.V.UnitaryThreeInertia.TorStep
variable {R : Type} [CommRing R]
variable {O : Type} [CommRing O] [Algebra O R] (𝒜 : ℤ → Submodule O R) [GradedAlgebra 𝒜]
namespace UpperTheory.V.UnitaryThreeInertia.TorStep
theorem _root_.solution (t : Oˣ) : GrMat 𝒜 (tor R (Units.map (algebraMap O R).toMonoidHom t)).val := by
  rw [tor_val]
  refine grMat_diagonal 𝒜 fun a => ?_
  rw [← map_zpow]
  exact SetLike.algebraMap_mem_graded 𝒜 _
end UpperTheory.V.UnitaryThreeInertia.TorStep
