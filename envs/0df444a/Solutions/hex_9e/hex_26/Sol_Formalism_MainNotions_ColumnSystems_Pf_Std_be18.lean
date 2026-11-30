-- Prove2me | solution 1 for Formalism.MainNotions.ColumnSystems.Pf.Std.be18
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T12:51:16.268753+00:00
-- url     : https://prove2.me/submissions/655f2f74-c15b-4785-a4e4-6481d9d82061

import Definitions.hex_b1.hex_a8.Def_Formalism_SharpRestriction_GrowthBounds_CoarseMultiplicity_CoarseMultiplicityAtIdentity
import Definitions.hex_9b.hex_cd.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_TopDegreeLeTwoB
import Definitions.hex_f1.hex_dc.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_CoarseDegreeAlternative
import Definitions.hex_35.hex_1b.Def_Formalism_SharpRestriction_GrowthBounds_CoarseMultiplicity_PolyUpperBoundDelta

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.ColumnSystems Formalism.MainNotions.ColumnSystems.Pf
open Formalism.MainNotions.G
variable {s r : ℕ} {p : ℕ} {S : SegData s} {b' de be aS Q : ℝ}
variable {C0 Cde CE1 CE2 : ℝ} {X : Loc}
namespace Formalism.MainNotions.ColumnSystems.Pf
namespace Std
theorem _root_.solution (St : Std C0 Cde CE1 CE2 1 X) :
    _root_.Formalism.MainNotions.ColumnSystems.Pf.be X C0 ≤ X.de C0 Cde / 2 - 18 * eps X C0 := by
  have := St.beLe
  unfold eps
  linarith [this, (by ring : 18 * (X.N1 * X.La C0 / X.k) = 18 * X.N1 * X.La C0 / X.k)]
end Std
end Formalism.MainNotions.ColumnSystems.Pf
