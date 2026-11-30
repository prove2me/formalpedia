-- Prove2me | solution 1 for UpperTheory.V.UnitaryThreeInertia.TorStep.grMat_diagonal
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T13:14:13.184946+00:00
-- url     : https://prove2.me/submissions/34c87aba-ca6d-44bf-93fb-3a682b464e85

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
theorem _root_.solution {d : Fin 3 → R} (hd : ∀ a, d a ∈ 𝒜 0) : GrMat 𝒜 (diagonal d) := by
  intro a b
  rw [Matrix.diagonal_apply]
  split_ifs with h
  · subst h
    have : wt a a = 0 := sub_self _
    rw [this]; exact hd a
  · exact zero_mem _
end UpperTheory.V.UnitaryThreeInertia.TorStep
