-- Prove2me | solution 1 for Formalism.MainNotions.flipOneThree.Pf.RS.unit_of_res_ne
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T22:11:21.054482+00:00
-- url     : https://prove2.me/submissions/37244e47-4188-4ef7-ae08-6f0f31fb8230

import Definitions.hex_c0.hex_8b.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_MapMDetUnit
import Definitions.hex_ad.hex_c9.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_RhoUpperBoundSmallDepth

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.flipOneThree Formalism.MainNotions.flipOneThree.Pf
open Formalism.MainNotions.G Formalism.MainNotions.flipOneThree Formalism.MainNotions.G.LatticeSystems
variable {p n' : ℕ} (R : RS p n') {k : ℕ}
namespace Formalism.MainNotions.flipOneThree.Pf
namespace RS
theorem _root_.solution {x : R.W} (h : R.res x ≠ 0) : IsUnit x := by
  have hp : IsLocalRing.maximalIdeal R.W = Ideal.span {(p : R.W)} :=
    (IsDiscreteValuationRing.irreducible_iff_uniformizer _).1 R.std.1.p_unif
  by_contra hu
  apply h
  rw [RS.res, Ideal.Quotient.eq_zero_iff_mem, ← hp]
  exact (IsLocalRing.mem_maximalIdeal x).2 hu
end RS
end Formalism.MainNotions.flipOneThree.Pf
