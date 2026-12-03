-- Prove2me | solution 1 for Formalism.MainNotions.Gaps.LevGap.pz_ne_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T07:49:11.398839+00:00
-- url     : https://prove2.me/submissions/a9e15059-9c21-4cf1-9a39-3c80a5a897ec

import Definitions.hex_5b.hex_a9.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_LevGapFacts
import Definitions.hex_a8.hex_19.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_LevGapLat

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.Gaps Formalism.MainNotions.Gaps.LevGap
open NumberField Formalism.UG Formalism.BasicNotions
variable {E : Type} [Field E] [NumberField E] {n : Type} [Fintype n] [DecidableEq n]
variable (σ : E →+* E) {i0 : n} {pz : 𝓞 E} {T : ℕ}
namespace Formalism.MainNotions.Gaps.LevGap
theorem _root_.solution (hT : T ≠ 0) (hpz : (pz : E) * σ (pz : E) = (T : E)) : (pz : E) ≠ 0 := by
  intro h
  rw [h, zero_mul] at hpz
  exact hT (by exact_mod_cast hpz.symm)
end Formalism.MainNotions.Gaps.LevGap
