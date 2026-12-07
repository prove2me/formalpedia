-- Prove2me | solution 1 for Formalism.BasicNotions.CmpTie.theta_deRham_compat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T19:59:35.353302+00:00
-- url     : https://prove2.me/submissions/2cc05be8-a491-4da9-bd50-8b35e22be65f

import Definitions.hex_9a.hex_55.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_CrystallineComparison_CFDefs
import Definitions.hex_12.hex_71.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_CrystallineComparison_CFPlain
import Theorems.hex_c0.hex_5f.Thm_Cmp6_compat_native


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.BasicNotions Formalism.BasicNotions.CmpTie
open Formalism.BasicNotions Formalism.BasicNotions.Loc
open scoped Formalism.Per
variable (l : ℕ) [Fact l.Prime]
set_option maxRecDepth 20000
namespace Formalism.BasicNotions.CmpTie
theorem _root_.solution : ∀ y : Per.BdRp l, Per6.θD l (equivDeRhamPlus l y) = Per.θD l y := by
  intro y
  exact (Cmp6.compat_native l).2.2.2.1 y
end Formalism.BasicNotions.CmpTie
