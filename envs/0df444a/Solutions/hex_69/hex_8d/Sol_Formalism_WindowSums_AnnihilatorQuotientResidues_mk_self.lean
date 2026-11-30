-- Prove2me | solution 1 for Formalism.WindowSums.AnnihilatorQuotientResidues.mk_self
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T12:58:50.811489+00:00
-- url     : https://prove2.me/submissions/c99c0ab8-362a-467c-8558-85f2408d33c3

import Definitions.hex_a9.hex_fc.Def_Formalism_WindowSums_Statement
import Definitions.hex_8c.hex_16.Def_Formalism_WindowSums_AnnihilatorPolynomials_FirstCoefficientBoundHolds

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.WindowSums
open PowerSeries
open Formalism.WindowSums.AnnihilatorQuotientResidues
variable {O : Type} [CommRing O]
namespace Formalism.WindowSums.AnnihilatorQuotientResidues
theorem _root_.solution (ϖ : O) : Ideal.Quotient.mk (Ideal.span {ϖ}) ϖ = 0 :=
  (Ideal.Quotient.eq_zero_iff_mem).mpr (Ideal.mem_span_singleton_self ϖ)
end Formalism.WindowSums.AnnihilatorQuotientResidues
