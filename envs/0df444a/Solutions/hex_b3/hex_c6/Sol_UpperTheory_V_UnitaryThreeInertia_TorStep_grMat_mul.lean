-- Prove2me | solution 1 for UpperTheory.V.UnitaryThreeInertia.TorStep.grMat_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T13:14:11.018359+00:00
-- url     : https://prove2.me/submissions/1119217a-8f39-486d-acb8-f1ac3d1730a7

import Definitions.hex_fb.hex_0e.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeDeformations_IsCharZeroPt
import Definitions.hex_bd.hex_4b.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeDeformations_TorStep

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
theorem _root_.solution {X Y : Matrix (Fin 3) (Fin 3) R} (hX : GrMat 𝒜 X) (hY : GrMat 𝒜 Y) : GrMat 𝒜 (X * Y) := by
  intro a b
  rw [Matrix.mul_apply]
  refine Submodule.sum_mem _ fun c _ => ?_
  have : wt a b = wt a c + wt c b := by unfold wt; ring
  rw [this]
  exact SetLike.mul_mem_graded (hX a c) (hY c b)
end UpperTheory.V.UnitaryThreeInertia.TorStep
