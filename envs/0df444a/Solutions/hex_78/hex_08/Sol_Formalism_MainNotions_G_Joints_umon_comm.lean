-- Prove2me | solution 1 for Formalism.MainNotions.G.Joints.umon_comm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T12:35:57.862491+00:00
-- url     : https://prove2.me/submissions/957a5b1c-c949-491e-a370-6c6fc5c3bfad

import Definitions.hex_b0.hex_27.Def_Formalism_SharpRestriction_GrowthBounds_Lemma5aAt
import Definitions.hex_f1.hex_3d.Def_Formalism_SharpRestriction_GrowthBounds_ProjectionOfIsotypicDecomposition
import Theorems.hex_a0.hex_26.Thm_Formalism_BasicNotions_DGamDef_one
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_ef.hex_5e.Thm_Formalism_GradedWeylDivisibility_CoeffHom_one
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset Formalism.MainNotions.G
open Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.Joints
variable {n : ℕ} {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
namespace Formalism.MainNotions.G.Joints
theorem _root_.solution (E : GLOps n K V) (A : Module.End K V) (hA : ∀ a b x, A (E a b x) = E a b (A x))
    (u : Module.End K V) (hu : u ∈ Umon E) (x : V) : A (u x) = u (A x) := by
  unfold Umon at hu
  induction hu using Submonoid.closure_induction generalizing x with
  | mem y hy =>
    obtain ⟨ab, rfl⟩ := hy
    exact hA _ _ x
  | one => rfl
  | mul y z _ _ hy hz =>
    show A (y (z x)) = y (z (A x))
    rw [hy, hz]
end Formalism.MainNotions.G.Joints
