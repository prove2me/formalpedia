-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_heightLowerBound_5b9eecbc90b5
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T11:52:30.581807+00:00
-- url     : https://prove2.me/submissions/d8aea0d4-45e9-4ebb-a30e-180912283fcc

import Mathlib
import Definitions.hex_f3.hex_0c.Def_GroundTheory_HeightsAndTheta_Heights_HeightsOfSets_FiniteSupportHeight
import Definitions.hex_3a.hex_a1.Def_GroundTheory_HeightsAndTheta_Heights_HeightsOfSets_LowerBound
import Theorems.hex_a1.hex_f3.Thm_P2M_GroundTheory_Heights__Heights_neg_le_height_of_chartForm_78b11ff912b9

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights
open MvPolynomial NumberField
noncomputable section
variable {ι : Type} [Fintype ι] [DecidableEq ι] {n : ι → ℕ}
namespace GroundTheory.Heights₂.Heights
theorem _root_.solution : HeightLowerBound.Statement := by
  intro ι _ _ n P A J _ s C hs hnz x hx
  obtain ⟨j, c, d, e, he, hc, hex⟩ := hnz x hx
  exact neg_le_height_of_chartForm (s j) (hs j) hx he hc hex
end GroundTheory.Heights₂.Heights
