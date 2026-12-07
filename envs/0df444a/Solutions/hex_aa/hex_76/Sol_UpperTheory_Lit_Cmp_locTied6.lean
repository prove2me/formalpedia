-- Prove2me | solution 1 for UpperTheory.Lit.Cmp.locTied6
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T22:15:26.155628+00:00
-- url     : https://prove2.me/submissions/9cff404a-d97d-44ac-abe2-eff3ccc80f57

import Definitions.hex_ec.hex_44.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_CrystallineComparison_LocalComparisonFromAlternative
import Definitions.hex_44.hex_20.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_LocalComparison_LocTied6
import Theorems.hex_fe.hex_17.Thm_Formalism_BasicNotions_CmpTie_locTied6_F


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

namespace UpperTheory.Lit.Cmp
theorem _root_.solution : ∀ (l : ℕ) [inst : Fact (Nat.Prime l)] (P : Formalism.BasicNotions.LocPrime l) (AI : Formalism.BasicNotions.LocAinf l P),
    Nonempty (Formalism.BasicNotions.LocTied l P AI) → Nonempty (Formalism.BasicNotions.LocTied6 l P AI) :=
  Formalism.BasicNotions.CmpTie.locTied6_F
end UpperTheory.Lit.Cmp
