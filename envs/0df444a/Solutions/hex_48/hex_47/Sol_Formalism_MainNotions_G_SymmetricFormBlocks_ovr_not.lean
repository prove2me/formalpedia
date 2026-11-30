-- Prove2me | solution 1 for Formalism.MainNotions.G.SymmetricFormBlocks.ovr_not
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T16:25:43.185602+00:00
-- url     : https://prove2.me/submissions/2c333d12-0dc2-46a1-b0ca-dbafb91510b6

import Definitions.hex_e1.hex_59.Def_Formalism_SharpRestriction_GrowthBounds_MonomialFactorials_BlockBoundUniformiser
import Definitions.hex_ce.hex_3f.Def_Formalism_SharpRestriction_GrowthBounds_MonomialFactorials_BoxOfFibres

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.SymmetricFormBlocks
open MvPolynomial Finset Formalism.MainNotions.G Formalism.MainNotions.flipOneThree Formalism.MainNotions.G.CountingStatementReduction
variable {s t : ℕ} (u : Fin t → Fin s)
namespace Formalism.MainNotions.G.SymmetricFormBlocks
theorem _root_.solution (a : Fin s → ℕ) (n : Fin t → ℕ) (l : Fin s) (h : ¬ ∃ i, u i = l) : ovr u a n l = a l := dif_neg h
end Formalism.MainNotions.G.SymmetricFormBlocks
