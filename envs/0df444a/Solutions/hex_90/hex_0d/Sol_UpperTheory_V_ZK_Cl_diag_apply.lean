-- Prove2me | solution 1 for UpperTheory.V.ZK.Cl.diag_apply
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T15:53:48.986409+00:00
-- url     : https://prove2.me/submissions/90624ec3-537d-4a92-b019-7687b1e6d89c

import Definitions.hex_e1.hex_f1.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_ClassCounting_LemmaKOfSteps
import Definitions.hex_40.hex_8a.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_ClassCounting_LatticeBlockClasses_DiagApply

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Polynomial
open UpperTheory UpperTheory.V UpperTheory.V.ZK UpperTheory.V.ZK.Cl
variable {L F : Type} [Field L] [NumberField L] [Field F] [NumberField F] [Algebra L F] {J : Type}
namespace UpperTheory.V.ZK.Cl
theorem _root_.solution (u : J → Fˣ) (x : J → F) (j : J) : diag L u x j = (u j : F) * x j := rfl
end UpperTheory.V.ZK.Cl
