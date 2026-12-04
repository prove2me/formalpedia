-- Prove2me | solution 1 for P2M_Formalism_BasicNotions_CmpTie_Compat___185397b8dba4
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T14:11:46.577489+00:00
-- url     : https://prove2.me/submissions/e2e4eece-841d-4670-a55f-4381a91197b5

import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_8c.hex_b8.Def_Development_WeilBound_CoreStatements_CrystallinePeriodRings_LocTied6
import Definitions.hex_81.hex_4f.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_CrystallineComparison_ZD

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
variable {l} {eB : Per.Bcris l ≃+* Per6.Bcris l} {eD : Per.BdR l ≃+* Per6.BdR l} {eP : Per.BdRp l ≃+* Per6.BdRp l}
namespace Formalism.BasicNotions.CmpTie
namespace Compat
theorem _root_.solution (h : Compat l eB eD eP) :
    ∀ y : Per.BdRp l, Per6.θD l (eP y) = Per.θD l y :=
  h.2.2.2.1
end Compat
end Formalism.BasicNotions.CmpTie
