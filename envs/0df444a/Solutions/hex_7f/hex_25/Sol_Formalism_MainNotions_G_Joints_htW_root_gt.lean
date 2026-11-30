-- Prove2me | solution 1 for Formalism.MainNotions.G.Joints.htW_root_gt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T12:55:33.92672+00:00
-- url     : https://prove2.me/submissions/af9486a6-2453-4de8-8e6b-e1f1b23a550c

import Definitions.hex_b0.hex_27.Def_Formalism_SharpRestriction_GrowthBounds_Lemma5aAt
import Definitions.hex_f1.hex_3d.Def_Formalism_SharpRestriction_GrowthBounds_ProjectionOfIsotypicDecomposition
import Theorems.hex_cd.hex_a2.Thm_Formalism_MainNotions_G_Joints_isoW_htW_root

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
theorem _root_.solution (mu : Fin n → ℤ) (a b : Fin n) (hab : b < a) : htW (mu + rootW a b) < htW mu := by
  rw [isoW_htW_root]
  have : (b.val : ℤ) < (a.val : ℤ) := by exact_mod_cast hab
  omega
end Formalism.MainNotions.G.Joints
