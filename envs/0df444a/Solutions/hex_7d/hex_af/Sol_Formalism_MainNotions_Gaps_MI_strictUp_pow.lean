-- Prove2me | solution 1 for Formalism.MainNotions.Gaps.MI.strictUp_pow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T21:00:31.176954+00:00
-- url     : https://prove2.me/submissions/e36366ae-9742-4df0-96e8-c2ff6c32a4e0

import Definitions.hex_ff.hex_ee.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_MassIntegralStmt
import Definitions.hex_9c.hex_68.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_MassIntegralIdx
import Theorems.hex_1b.hex_c5.Thm_Formalism_MainNotions_Gaps_MI_strictUp_mul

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
theorem _root_.solution {A : Matrix (Fin k) (Fin k) F} (hA : StrictUp 1 A) (d : ℕ) :
    StrictUp d (A ^ d) := by
  induction d with
  | zero =>
    intro i j hij
    rw [pow_zero, Matrix.one_apply_ne]
    intro h
    subst h
    omega
  | succ d ih =>
    rw [pow_succ]
    exact strictUp_mul ih hA
end Formalism.MainNotions.Gaps.MI
