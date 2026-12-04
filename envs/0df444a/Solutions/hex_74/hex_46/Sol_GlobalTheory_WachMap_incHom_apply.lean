-- Prove2me | solution 1 for GlobalTheory.WachMap.incHom_apply
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T14:15:04.531598+00:00
-- url     : https://prove2.me/submissions/c2b411f1-c823-46fb-9b4b-a6e2da377877

import Mathlib
import Definitions.hex_a7.hex_da.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RankOfMulEqOne
import Definitions.hex_3c.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WachRingFactsUnramifiedLevelOneStatement
import Definitions.hex_4a.hex_9e.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_HeckeLFunctionIdealEulerProduct
import Definitions.hex_c3.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsWachModuleMapMatrixReductionComm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open NumberField PowerSeries Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.CohomologicalDescent Formalism.CohomologicalDescent.HeightDescentMinors Formalism.CohomologicalDescent.FrobeniusPeriodChange IsLocalRing GlobalTheory.WachPlace
open GlobalTheory GlobalTheory.WachMap
namespace GlobalTheory.WachMap
theorem _root_.solution (l : ℕ) [Fact l.Prime] (O : Type) [CommRing O] [Algebra ℤ_[l] O] (y : O⟦X⟧) :
    incHom l O y = inc l O y := rfl
end GlobalTheory.WachMap
