-- Prove2me | solution 1 for UpperTheory.KStar.Cyc.mem_of_rootsExt_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T02:35:36.545312+00:00
-- url     : https://prove2.me/submissions/d3f5c5bb-4ece-4cd0-acf6-f8392850cc6b

import Mathlib
import Definitions.hex_b8.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_DataNLoc
import Definitions.hex_3f.hex_68.Def_Development_AutomorphicArithmetic_PrimeDiscriminants_CycImage
import Definitions.hex_ec.hex_f4.Def_Development_AutomorphicArithmetic_CyclotomicBounds_FiniteDimensionalRoots

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.Loc Polynomial
open UpperTheory UpperTheory.KStar UpperTheory.KStar.Cyc
variable {l : ℕ} [Fact l.Prime]
namespace UpperTheory.KStar.Cyc
theorem _root_.solution {M : ℕ} (hM : M ≠ 0) {LL : FinExt l} (h : (rootsExt l M hM).1 ≤ LL.1) (x : Om l)
    (hx : x ^ M = 1) : x ∈ LL.1 :=
  h (IntermediateField.subset_adjoin _ _ hx)
end UpperTheory.KStar.Cyc
