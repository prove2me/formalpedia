-- Prove2me | solution 1 for Formalism.MainNotions.G.Joints.PGe_add
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T20:27:22.983053+00:00
-- url     : https://prove2.me/submissions/75fbcfd4-1419-405c-b795-811483e6c436

import Definitions.hex_b0.hex_27.Def_Formalism_SharpRestriction_GrowthBounds_Lemma5aAt
import Definitions.hex_f1.hex_3d.Def_Formalism_SharpRestriction_GrowthBounds_ProjectionOfIsotypicDecomposition
import Theorems.hex_d3.hex_9f.Thm_Formalism_MainNotions_G_Joints_LGe_add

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
variable {σ : Type*}
namespace Formalism.MainNotions.G.Joints
theorem _root_.solution {k : ℤ} {H G : MvPolynomial σ (LaurentPolynomial B)} (hH : PGe k H) (hG : PGe k G) :
    PGe k (H + G) := by
  intro m; rw [MvPolynomial.coeff_add]; exact LGe_add (hH m) (hG m)
end Formalism.MainNotions.G.Joints
