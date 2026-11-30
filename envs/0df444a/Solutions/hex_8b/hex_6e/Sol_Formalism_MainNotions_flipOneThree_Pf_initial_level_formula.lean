-- Prove2me | solution 1 for Formalism.MainNotions.flipOneThree.Pf.initial_level_formula
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T22:18:00.045126+00:00
-- url     : https://prove2.me/submissions/44dfbca4-9a66-4e00-86f8-c4187f9c3648

import Definitions.hex_13.hex_84.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_FourDepthLtConductorOfBounds
import Definitions.hex_a4.hex_09.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_InitialLevelFormula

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
open Formalism.MainNotions.G Formalism.MainNotions.flipOneThree
namespace Formalism.MainNotions.flipOneThree.Pf
theorem _root_.solution (K : Cst) (X : Dat) (A B : X.TT → ℕ) :
    X.t0 K A B = (∑ j : Fin (numSeg X.TT), ∑ i : Fin (segS X.TT j),
        min ((ex B (segPos X.TT j i) : ℕ) : ℝ)
          (((ex A (segStart X.TT j) : ℕ) : ℝ) / (X.p : ℝ) ^ ((segDists X.TT j).get i))) +
      K.Ct * X.N * ((X.a : ℝ) / (X.p : ℝ) ^ 2 + X.b' / X.p + LaI K.C₀ X.N₁ X.a * X.a / (X.p * X.k) +
        LaI K.C₀ X.N₁ X.a * X.b' / X.k + X.k * (X.p : ℝ) ^ X.G' +
        (X.p : ℝ) ^ X.G' * ((X.cStar : ℝ) + 2 * X.N * X.ccl + 2 * X.n' * X.ccl)) := by
  unfold Dat.t0 t0I t0G4 Dat.c4 Dat.N Dat.k
  push_cast
  ring
end Formalism.MainNotions.flipOneThree.Pf
