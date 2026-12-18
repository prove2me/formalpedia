-- Prove2me | solution 1 for UpperTheory.CBC.SatakeConjugationGLMap.Tj_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-18T10:08:19.517774+00:00
-- url     : https://prove2.me/submissions/159c6746-b807-4d93-a5d1-92e8a4fa3707

import Definitions.hex_87.hex_94.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CyclicBaseChange_SConjSpaceC
import Definitions.hex_60.hex_65.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LocalComponentsThetaPull
import Definitions.hex_9c.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DefiniteUnitaryClassSetFinite
import Definitions.hex_b1.hex_06.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnramifiedFactorEqProductAbove
import Definitions.hex_6e.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsIrreducibleFixed
import Definitions.hex_2b.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsEquivOfIsSubquotient
import Definitions.hex_4f.hex_dc.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CyclicBaseChange_PSConjSatR

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain GlobalTheory.CuspRep
open UpperTheory UpperTheory.CBC UpperTheory.CBC.SatakeConjugationGLMap
variable {n : ℕ}
namespace UpperTheory.CBC.SatakeConjugationGLMap
theorem _root_.solution {L : Type} [Field L] (O : Subring L) (ϖ : L) (j : ℕ) :
    Formalism.UG.Tj ℂ n O ϖ j = Set.indicator {g | InS O ϖ j g} 1 := rfl
end UpperTheory.CBC.SatakeConjugationGLMap
