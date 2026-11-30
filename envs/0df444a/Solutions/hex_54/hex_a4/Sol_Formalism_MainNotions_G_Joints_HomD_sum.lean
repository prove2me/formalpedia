-- Prove2me | solution 1 for Formalism.MainNotions.G.Joints.HomD.sum
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T07:39:21.100759+00:00
-- url     : https://prove2.me/submissions/e156e5cc-caed-4f23-8b85-cc434c8cf73e

import Definitions.hex_b0.hex_27.Def_Formalism_SharpRestriction_GrowthBounds_Lemma5aAt
import Definitions.hex_f1.hex_3d.Def_Formalism_SharpRestriction_GrowthBounds_ProjectionOfIsotypicDecomposition
import Theorems.hex_99.hex_90.Thm_Formalism_MainNotions_G_Joints_HomD_zero
import Theorems.hex_e4.hex_cf.Thm_Formalism_MainNotions_G_Joints_HomD_add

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
theorem _root_.solution {α : Type*} (s : Finset α) (f : α → MvPolynomial (Fin N × Fin n) R)
    (h : ∀ a ∈ s, HomD de (f a)) : HomD de (∑ a ∈ s, f a) :=
  Finset.sum_induction f (HomD de) (fun _ _ => HomD.add) HomD.zero h
end HomD
end Formalism.MainNotions.G.Joints
