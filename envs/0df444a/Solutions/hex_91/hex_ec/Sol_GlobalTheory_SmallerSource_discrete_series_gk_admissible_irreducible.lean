-- Prove2me | solution 1 for GlobalTheory.SmallerSource.discrete_series_gk_admissible_irreducible
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T14:12:01.084704+00:00
-- url     : https://prove2.me/submissions/12b08a0f-bbea-470d-bf2d-7b7f7af70741

import Mathlib
import Definitions.hex_55.hex_7e.Def_Formalism_SharpRestriction_Divisibility_SchurIrreducible
import Definitions.hex_c2.hex_29.Def_Formalism_LocalToGlobal_BesselHermitianTheta_DefsReal
import Definitions.hex_14.hex_86.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsFockIPOfFockData
import Definitions.hex_ea.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LowestKTypesJointShapeBlockUnitaryStatement
import Definitions.hex_66.hex_18.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LowestKTypesJointShapeBlockInUnitarySStatement
import Definitions.hex_99.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LowestTypeNotJointShapeSmallerPairsStatement
import Definitions.hex_9b.hex_37.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DegWBlattnerLeOfBlattnerConeStatement
import Definitions.hex_59.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FockMinimalKTypeSecondMemberStatement
import Definitions.hex_02.hex_85.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_NoIntertwinerSmallerFockToDiscreteSeries

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions.TH Formalism.MainNotions.SchurIrreducible GlobalTheory.FockAlg
open GlobalTheory GlobalTheory.SmallerSource
namespace GlobalTheory.SmallerSource
theorem _root_.solution (X : ProvA) (h5 : admQ5 X) {r s : ℕ} (hrs : 1 ≤ r + s) (lam : Ix r s → ℚ) :
    AdmGK (X.ds r s lam).HK ∧ IrrGK (X.ds r s lam).HK := by
  obtain ⟨hU, -, -⟩ := h5 r s hrs
  set D := X.ds r s lam
  exact (hU D.U ⟨D.nontriv, D.irred⟩).2.2 D.HK D.ι ⟨D.ι_inj, D.ι_range, D.der⟩
end GlobalTheory.SmallerSource
