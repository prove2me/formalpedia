-- Prove2me | solution 1 for Formalism.RepresentationBoundsCohomology.split_summand_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T21:02:29.217088+00:00
-- url     : https://prove2.me/submissions/dfc778a3-ae74-4b87-9546-edc00b6e1022

import Definitions.hex_4a.hex_bd.Def_Formalism_WachLatticeTwists_StatementSplit
import Definitions.hex_4d.hex_3b.Def_Formalism_CharacterColumnKernels_IdempotentNormalForms_CharacterColumnKernelsOfBlockChiCOfBlockChiOne
import Definitions.hex_04.hex_1a.Def_Formalism_WachLatticeTwists_TorsionLengthCounts_TheoremFiveSplitOfBounds

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Finset Classical
noncomputable section
open Formalism Formalism.RepresentationBoundsCohomology
namespace Formalism.RepresentationBoundsCohomology
theorem _root_.solution (a x c h y1 y2 L : ℕ∞) (j n : ℕ) (hj : j ≤ n) (hL : L ≤ y1 + y2) :
    a + (j : ℕ∞) * x + c + h + L ≤ a + (n : ℕ∞) * x + c + h + y1 + y2 := by
  rw [add_assoc (a + (n : ℕ∞) * x + c + h)]
  have : (j : ℕ∞) ≤ (n : ℕ∞) := by exact_mod_cast hj
  gcongr
end Formalism.RepresentationBoundsCohomology
