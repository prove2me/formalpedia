-- Prove2me | solution 1 for P2M_Formalism_MainNotions_StandardLattice_facProd_pos__3b52e3429b5c
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T11:28:34.661769+00:00
-- url     : https://prove2.me/submissions/16672c54-4693-4dd6-857c-d256a4bd1024

import Definitions.hex_c9.hex_b5.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_LemmaFiveOneOfTheoremTwo
import Definitions.hex_21.hex_fc.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_LogFactorialProductDifference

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
theorem _root_.solution (N : ℕ) : 0 < facProd N :=
  Finset.prod_pos fun i _ => by exact_mod_cast Nat.factorial_pos i
end Formalism.MainNotions.StandardLattice
