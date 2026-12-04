-- Prove2me | solution 1 for GlobalTheory.PsCo.PcEF.MatrixRepresentation.range_mat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T21:31:35.681757+00:00
-- url     : https://prove2.me/submissions/49d070eb-4175-4a80-bb0a-f1b84d04f8de

import Definitions.hex_63.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DatumEquiv
import Definitions.hex_45.hex_c2.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_KoszulLowersPower
import Definitions.hex_c2.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryRepUpqMatrixFunction
import Theorems.hex_c5.hex_28.Thm_Formalism_REAL_isClosedEmbeddingMatrix


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.PsCo GlobalTheory.PsCo.PcEF GlobalTheory.PsCo.PcEF.MatrixRepresentation
variable {n : ℕ} (ε : Fin n → Bool) {X : Type} [NormedAddCommGroup X] [InnerProductSpace ℂ X]
namespace GlobalTheory.PsCo.PcEF.MatrixRepresentation
theorem _root_.solution : Set.range (mat ε) = Formalism.MainNotions.S.UJset ε := (Formalism.REAL.isClosedEmbeddingMatrix n ε).2
end GlobalTheory.PsCo.PcEF.MatrixRepresentation
