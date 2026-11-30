-- Prove2me | solution 1 for Formalism.ExponentWindows.coord_levelRel
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T19:40:38.07499+00:00
-- url     : https://prove2.me/submissions/8b85881f-5b90-43e0-b4a7-62a90ff291f5

import Mathlib
import Definitions.hex_81.hex_f6.Def_Formalism_DistinguishedUnitIdeals_CoprimeProd
import Definitions.hex_15.hex_50.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_GroundTheory
import Definitions.hex_b6.hex_3f.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_LinExtEqZeroOfMemExt

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.ExponentWindows
open PowerSeries
variable {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] {r : ℕ}
namespace Formalism.ExponentWindows
theorem _root_.solution (ϖ : O) (N k : ℕ) (y : Fin r → PowerSeries O) (L : PowerSeries O)
    (d : Fin r → O) (i : Fin r) :
    (C (ϖ ^ N) • (C (ϖ ^ k) • y - L • cst d)) i = C (ϖ ^ N) * (C (ϖ ^ k) * y i - L * C (d i)) := by
  simp [cst, smul_eq_mul]
end Formalism.ExponentWindows
