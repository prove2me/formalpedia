-- Prove2me | solution 1 for PositivityTheory.RgJS.ElementarySymmetricRelation.hZ_of_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-30T15:34:22.178118+00:00
-- url     : https://prove2.me/submissions/6cef4b17-7bf8-45ae-9039-d5cbce0d1db7

import Definitions.hex_cf.hex_9b.Def_Development_WeilBound_RepresentationTheoryGL_JacquetShalikaBounds_CauchyIdentity_SchurJT
import Definitions.hex_6d.hex_f2.Def_Development_WeilBound_RepresentationTheoryGL_JacquetShalikaBounds_CauchyIdentity_ProductCoefficients_ElementaryRelationOfGenerating

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset PowerSeries
open PositivityTheory PositivityTheory.RgJS
open PositivityTheory.RgJS.ElementarySymmetricRelation
variable {m : ℕ}
namespace PositivityTheory.RgJS.ElementarySymmetricRelation
theorem _root_.solution (α : Fin m → ℂ) {p r : ℕ} (h : r ≤ p) : hZ ((p : ℤ) - r) α = hN (p - r) α := by
  rw [hZ, if_neg (by omega)]
  congr 1
  omega
end PositivityTheory.RgJS.ElementarySymmetricRelation
