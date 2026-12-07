-- Prove2me | solution 2 for Formalism.TruncatedSeriesCounting.TruncatedSeriesCountingIdentities.DetPolyApp.mem_mainNotions_iff_fromT
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T05:58:11.519491+00:00
-- url     : https://prove2.me/submissions/a188d665-5c5c-4e4b-8c94-3d6db65f731b

import Definitions.hex_57.hex_79.Def_Formalism_TruncatedSeriesCounting_LemmaDetPoly
import Definitions.hex_26.hex_3a.Def_Formalism_TruncatedSeriesCounting_TruncatedSeriesProofs_LemmaDetPoly
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Finset Classical Polynomial
noncomputable section
open Formalism Formalism.TruncatedSeriesCounting Formalism.TruncatedSeriesCounting.TruncatedSeriesCountingIdentities Formalism.TruncatedSeriesCounting.TruncatedSeriesCountingIdentities.DetPolyApp
open DetPolyCore
variable {O K Xs : Type*} [CommRing O] [CommRing K] [Algebra O K]
theorem solution {T : Subalgebra O (Xs → O)} {f : Xs → K} : f ∈ MainNotions T ↔ FromT T f := by 
  exact Iff.rfl
