-- Prove2me | solution 1 for Formalism.MainNotions.G.Joints.Kcol_succ
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T07:48:17.793612+00:00
-- url     : https://prove2.me/submissions/af6e2dd0-2be5-4d13-8db6-a389648adbe0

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
namespace Formalism.MainNotions.G.Joints
theorem _root_.solution (R : Type*) [CommRing R] {N n : ℕ} (mu : Fin (N + 1) → Fin n → ℤ) (c : ℤ) (j : ℕ) (h : j < N) :
    Kcol R mu c (j + 1) =
      colStep c (colH (mu (⟨j, h⟩ : Fin N).castSucc) c) (colH (mu (⟨j, h⟩ : Fin N).succ) c) (letVec R ⟨j, h⟩)
        (Kcol R mu c j) := by
  rw [Kcol, dif_pos h]
  rfl
end Formalism.MainNotions.G.Joints
