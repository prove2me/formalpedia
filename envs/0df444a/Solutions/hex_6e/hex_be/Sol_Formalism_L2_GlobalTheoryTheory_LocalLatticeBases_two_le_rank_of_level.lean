-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.two_le_rank_of_level
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T18:31:57.060819+00:00
-- url     : https://prove2.me/submissions/e941619b-4864-4c77-a326-63e9bb77a693

import Definitions.hex_d2.hex_21.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_Statement
import Definitions.hex_21.hex_26.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_DiamondPreservesRationalFormZero

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.LocalLatticeBases
open Formalism.BasicNotions Formalism.MainNotions.product_first_zeroth_parts Classical
variable (D : D7) (u : D.what₂.Word)
namespace Formalism.L2.GlobalTheoryTheory.LocalLatticeBases
theorem _root_.solution (i : ℕ) : 2 ≤ D.R.N i := by
  have := D.R.m_add_three_le_k; unfold Ranks.N; omega
end Formalism.L2.GlobalTheoryTheory.LocalLatticeBases
