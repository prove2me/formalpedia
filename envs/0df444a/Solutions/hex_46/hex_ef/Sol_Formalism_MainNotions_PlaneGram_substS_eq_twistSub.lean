-- Prove2me | solution 1 for Formalism.MainNotions.PlaneGram.substS_eq_twistSub
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T21:47:48.660565+00:00
-- url     : https://prove2.me/submissions/4ea87b1e-d669-49b1-9b52-965c91f0e00c

import Definitions.hex_87.hex_d2.Def_Formalism_SharpRestriction_GrowthBounds_MonomialOrderSegments_LiftBoundOfHypotheses
import Definitions.hex_b0.hex_27.Def_Formalism_SharpRestriction_GrowthBounds_Lemma5aAt
import Definitions.hex_f1.hex_3d.Def_Formalism_SharpRestriction_GrowthBounds_ProjectionOfIsotypicDecomposition
import Definitions.hex_6a.hex_73.Def_Formalism_SharpRestriction_GrowthBounds_GLWeightTheory
import Definitions.hex_01.hex_00.Def_Formalism_SharpRestriction_GrowthBounds_MonomialOrderSegments_BrBase
import Theorems.hex_76.hex_2b.Thm_Formalism_MainNotions_PlaneGram_sDiag_eq

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset
open Formalism Formalism.MainNotions Formalism.MainNotions.PlaneGram
variable {K : Type} [Field K]
namespace Formalism.MainNotions.PlaneGram
theorem _root_.solution {L : Type} [DecidableEq L] {r : ℕ} [NeZero r] (sg : L → Bool) (S : Finset L) :
    substS (lauι K r) sg S (hMat K r) (hInvT K r) =
      Formalism.MainNotions.G.twistSub (⟨sg⟩ : Formalism.MainNotions.G.Letters L) (↑S : Set L) (Formalism.MainNotions.G.lastIdx r) := by
  unfold substS Formalism.MainNotions.G.twistSub hMat hInvT Formalism.MainNotions.G.twistMat lauι
  rw [sDiag_eq, sDiag_eq]
  congr 1
  funext x
  by_cases hx : x.1 ∈ S
  · have hx' : x.1 ∈ (↑S : Set L) := hx
    rw [if_pos hx, if_pos hx']
    rfl
  · have hx' : x.1 ∉ (↑S : Set L) := hx
    rw [if_neg hx, if_neg hx']
end Formalism.MainNotions.PlaneGram
