-- Prove2me | solution 1 for Formalism.MainNotions.PlaneGram.Br.fact_mapDomain
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T21:49:44.617703+00:00
-- url     : https://prove2.me/submissions/9605c673-d23a-4a98-a555-6c56b8b60cf1

import Definitions.hex_01.hex_00.Def_Formalism_SharpRestriction_GrowthBounds_MonomialOrderSegments_BrBase
import Definitions.hex_a3.hex_6b.Def_Formalism_SharpRestriction_GrowthBounds_MonomialOrderSegments_AddMemSupportOfMemSupportCoefOut
import Definitions.hex_80.hex_c2.Def_Formalism_SharpRestriction_GrowthBounds_MonomialOrderSegments_Monomial
import Definitions.hex_02.hex_7d.Def_Formalism_SharpRestriction_GrowthBounds_MonomialOrderSegments_BrData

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
open Formalism.MainNotions.PlaneGram.Br
variable {K : Type} [Field K] {σ τ : Type} (f : σ → τ) (hf : Function.Injective f)
include hf
namespace Formalism.MainNotions.PlaneGram.Br
theorem _root_.solution (α : σ →₀ ℕ) : fact (α.mapDomain f) = fact α := by
  unfold fact
  exact Finsupp.prod_mapDomain_index_inj hf
end Formalism.MainNotions.PlaneGram.Br
