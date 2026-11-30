-- Prove2me | solution 1 for Formalism.MainNotions.G.Joints.HomD.neg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T07:13:42.458723+00:00
-- url     : https://prove2.me/submissions/9d3f1214-d9c1-4b31-bb4d-8ea0a95dc73f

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
variable {R : Type*} [CommRing R] {N n : ℕ} {de : Fin N → ℕ} {F G : MvPolynomial (Fin N × Fin n) R}
namespace Formalism.MainNotions.G.Joints
namespace HomD
theorem _root_.solution (hF : HomD de F) : HomD de (-F) := by
  intro m hm
  rw [MvPolynomial.support_neg] at hm
  exact hF m hm
end HomD
end Formalism.MainNotions.G.Joints
