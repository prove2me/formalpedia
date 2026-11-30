-- Prove2me | solution 1 for Formalism.MainNotions.G.Joints.LGe_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T07:55:42.880243+00:00
-- url     : https://prove2.me/submissions/9712d76b-c47a-4497-8a46-b8bcdd6199fa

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
open MvPolynomial Finset Formalism.MainNotions.G
open Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.Joints
variable {B : Type*} [CommRing B]
namespace Formalism.MainNotions.G.Joints
theorem _root_.solution {j k : ℤ} {f g : LaurentPolynomial B} (hf : LGe j f) (hg : LGe k g) : LGe (j + k) (f * g) := by
  intro e he
  have := AddMonoidAlgebra.support_coeff_mul_subset f g he
  obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_add.1 this
  exact add_le_add (hf a ha) (hg b hb)
end Formalism.MainNotions.G.Joints
