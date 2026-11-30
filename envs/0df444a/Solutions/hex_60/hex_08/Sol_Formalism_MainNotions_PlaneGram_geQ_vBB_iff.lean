-- Prove2me | solution 1 for Formalism.MainNotions.PlaneGram.geQ_vBB_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T12:19:14.781724+00:00
-- url     : https://prove2.me/submissions/1cf90a0d-4ba2-4f1b-a963-bf1c155416d8

import Definitions.hex_87.hex_d2.Def_Formalism_SharpRestriction_GrowthBounds_MonomialOrderSegments_LiftBoundOfHypotheses
import Definitions.hex_b0.hex_27.Def_Formalism_SharpRestriction_GrowthBounds_Lemma5aAt
import Definitions.hex_f1.hex_3d.Def_Formalism_SharpRestriction_GrowthBounds_ProjectionOfIsotypicDecomposition
import Definitions.hex_6a.hex_73.Def_Formalism_SharpRestriction_GrowthBounds_GLWeightTheory
import Definitions.hex_01.hex_00.Def_Formalism_SharpRestriction_GrowthBounds_MonomialOrderSegments_BrBase
import Theorems.hex_68.hex_5d.Thm_Formalism_MainNotions_PlaneGram_geQ_gen
import Theorems.hex_92.hex_a1.Thm_Formalism_MainNotions_PlaneGram_vBB_eq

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
open Formalism.MainNotions.G.GLWeightTheory
variable {p : ℕ} {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
namespace Formalism.MainNotions.PlaneGram
theorem _root_.solution (hp : p.Prime) (S : Formalism.MainNotions.G.UniformizedDVR p O) {σ : Type} (F : MvPolynomial σ (Formalism.MainNotions.G.KK O))
    (t : ℝ) : Formalism.MainNotions.PlaneGramData.geQ (Formalism.MainNotions.G.vBB (O := O) p F) t ↔ ((t : ℝ) : WithTop ℝ) ≤ vBB (vQ p S) F := by
  rw [vBB_eq hp S]
  exact geQ_gen _ t
end Formalism.MainNotions.PlaneGram
