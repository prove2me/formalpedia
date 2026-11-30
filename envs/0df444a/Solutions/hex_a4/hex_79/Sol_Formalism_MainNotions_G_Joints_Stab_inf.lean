-- Prove2me | solution 1 for Formalism.MainNotions.G.Joints.Stab_inf
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T12:36:05.366976+00:00
-- url     : https://prove2.me/submissions/5b777786-727a-49de-8d92-b4422e5caa15

import Definitions.hex_b0.hex_27.Def_Formalism_SharpRestriction_GrowthBounds_Lemma5aAt
import Definitions.hex_f1.hex_3d.Def_Formalism_SharpRestriction_GrowthBounds_ProjectionOfIsotypicDecomposition

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.MainNotions.G
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.Joints
variable {n : ℕ} {K V : Type*} [Field K] [AddCommGroup V] [Module K V] (E : GLOps n K V)
namespace Formalism.MainNotions.G.Joints
theorem _root_.solution (A B : Submodule K V) (hA : Stab E A) (hB : Stab E B) : Stab E (A ⊓ B) :=
  fun a b x hx => ⟨hA a b x hx.1, hB a b x hx.2⟩
end Formalism.MainNotions.G.Joints
