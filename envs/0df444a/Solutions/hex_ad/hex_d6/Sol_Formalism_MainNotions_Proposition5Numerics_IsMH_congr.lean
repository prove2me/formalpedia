-- Prove2me | solution 1 for Formalism.MainNotions.Proposition5Numerics.IsMH.congr
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-10T00:58:57.835162+00:00
-- url     : https://prove2.me/submissions/213e3b97-3906-41d8-92b5-6d3a20bb5d45

import Definitions.hex_96.hex_df.Def_Formalism_SharpRestriction_GrowthBounds_DiagonalSupport_ValLamOfSubset
import Definitions.hex_48.hex_02.Def_Formalism_SharpRestriction_GrowthBounds_DiagonalSupport_MemSupportSumMonomial

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.Proposition5Numerics
open Formalism.MainNotions.G
variable {A : Type*} [CommRing A] {ι : Type*} {n : ℕ}
namespace Formalism.MainNotions.Proposition5Numerics
namespace IsMH
theorem _root_.solution {P : MvPolynomial (ι × Fin n) A} {δ δ' : ι → ℕ} (h : IsMH P δ) (hd : ∀ i, δ i = δ' i) : IsMH P δ' :=
  fun m hm i => (h m hm i).trans (hd i)
end IsMH
end Formalism.MainNotions.Proposition5Numerics
