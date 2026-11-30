-- Prove2me | solution 1 for Formalism.MainNotions.StandardLattice.add_two_mul_add_one_sq_expand
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T13:05:02.315097+00:00
-- url     : https://prove2.me/submissions/3b5ecea3-4d70-440c-a749-b3a962a26937

import Definitions.hex_d7.hex_4f.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_PartFiveExplicitOfPropositions
import Definitions.hex_c9.hex_b5.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_LemmaFiveOneOfTheoremTwo

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.StandardLattice
open NumberField Formalism.BasicNotions Finset
namespace Formalism.MainNotions.StandardLattice
theorem _root_.solution (k s : ℕ) :
    (k + 2 * s + 1) ^ 2 = k * k + 4 * (s * k) + 4 * (s * s) + 2 * k + 4 * s + 1 := by
  ring
end Formalism.MainNotions.StandardLattice
