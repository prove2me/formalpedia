-- Prove2me | solution 1 for Formalism.MainNotions.N.blockHom_mulVec
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T12:43:51.105838+00:00
-- url     : https://prove2.me/submissions/0bd33175-f4ca-4562-8656-687c07d42b9e

import Mathlib
import Definitions.hex_ae.hex_d2.Def_Formalism_SharpRestriction_LevelLetterCocycles_JointConditionsZpowers_BaseLin

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.N
open Matrix
variable {Γ k : Type} [Group Γ] [Field k] {a b : ℕ}
namespace Formalism.MainNotions.N
theorem _root_.solution (A : Matrix (Fin a) (Fin a) k) (B : Matrix (Fin b) (Fin b) k) (u : Fin (a + b) → k) :
    splitRT k a b ((blockHom k a b (A, B)).mulVec u) =
      (A.mulVec (splitRT k a b u).1, B.mulVec (splitRT k a b u).2) := by
  have h1 : blockHom k a b (A, B) = LinearMap.toMatrix'
      ((splitRT k a b).symm.conjRingEquiv ((Matrix.toLin' A).prodMap (Matrix.toLin' B))) := rfl
  rw [h1, LinearMap.toMatrix'_mulVec]
  first
  | (change splitRT k a b ((splitRT k a b).symm
        (((Matrix.toLin' A).prodMap (Matrix.toLin' B)) (splitRT k a b u))) = _
     rw [LinearEquiv.apply_symm_apply]
     simp [Matrix.toLin'_apply])
  | (simp [LinearEquiv.conjRingEquiv_apply, LinearEquiv.conj_apply, Matrix.toLin'_apply]; done)
end Formalism.MainNotions.N
