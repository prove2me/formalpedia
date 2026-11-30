-- Prove2me | solution 1 for Formalism.MainNotions.G.Joints.isoH_E_mem_Umon
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T12:38:52.53848+00:00
-- url     : https://prove2.me/submissions/17855b6c-7cb1-4354-92ef-36d11bc2551b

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
variable {n : ℕ} {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
namespace Formalism.MainNotions.G.Joints
theorem _root_.solution (E : GLOps n K V) (a b : Fin n) : E a b ∈ Umon E :=
  Submonoid.subset_closure ⟨(a, b), rfl⟩
end Formalism.MainNotions.G.Joints
