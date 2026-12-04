-- Prove2me | solution 1 for GlobalTheory.UnitaryHeckeBaseChange.finPart_mem_intAE_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T16:18:47.073145+00:00
-- url     : https://prove2.me/submissions/227bf279-7363-430c-a23e-910d354b20ce

import Mathlib
import Definitions.hex_20.hex_9e.Def_Formalism_UnipotentAdelicQuotients_ThmBInHecke
import Definitions.hex_ce.hex_67.Def_Development_AbelianVarietyTheory_BlockTheory_AdelicCMFields_UnitaryHeckeCharacterIdele
import Definitions.hex_3e.hex_65.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsHeckeCharacterOfUnitaryTensorIdeles
import Definitions.hex_7c.hex_75.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsCmAdeleUnitCharacterReadingHeckeChar
import Definitions.hex_35.hex_01.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsNeZeroAdeleCharEqCompMulTotallyReal
import Definitions.hex_ab.hex_78.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ContinuousInfiniteAdeleMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain HeckeCharacterZeroLocus.ThmBIn GlobalTheory.IndefiniteRowSideFullHecke.UnitaryHeckeCharacterIdele
open scoped TensorProduct
open GlobalTheory GlobalTheory.UnitaryHeckeBaseChange
variable (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
variable {F E}
variable (F E)
variable {F E}
namespace GlobalTheory.UnitaryHeckeBaseChange
theorem _root_.solution (z : AE F E) :
    finPart F E z ∈ intAE F E ↔ ∀ Q, (toAdele F E z).2 Q ∈ Q.adicCompletionIntegers E := by
  obtain ⟨ι, -, h1, h2⟩ := exists_finite F E
  rw [h1, h2]
end GlobalTheory.UnitaryHeckeBaseChange
