-- Prove2me | solution 1 for Formalism.MainNotions.Gaps.MI.strictUp_pow_eq_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T21:12:52.853418+00:00
-- url     : https://prove2.me/submissions/a719852a-9744-4041-83f0-13109b1b811f

import Definitions.hex_ff.hex_ee.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_MassIntegralStmt
import Definitions.hex_9c.hex_68.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_MassIntegralIdx
import Theorems.hex_7d.hex_af.Thm_Formalism_MainNotions_Gaps_MI_strictUp_pow

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.Gaps Formalism.MainNotions.Gaps.MI
open Formalism.MainNotions.Inhab Formalism.BasicNotions Formalism.MainNotions.StandardLattice
variable {F : Type} [CommRing F] {k : ℕ}
namespace Formalism.MainNotions.Gaps.MI
theorem _root_.solution {A : Matrix (Fin k) (Fin k) F} (hA : StrictUp 1 A) {d : ℕ}
    (hd : k ≤ d) : A ^ d = 0 := by
  ext i j
  exact strictUp_pow hA d i j (by have := j.isLt; omega)
end Formalism.MainNotions.Gaps.MI
