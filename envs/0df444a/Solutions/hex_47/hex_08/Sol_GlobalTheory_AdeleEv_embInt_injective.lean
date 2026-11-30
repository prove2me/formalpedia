-- Prove2me | solution 1 for GlobalTheory.AdeleEv.embInt_injective
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T02:20:34.04299+00:00
-- url     : https://prove2.me/submissions/337ff2a8-4eec-41f4-b030-8b24c4adad96

import Mathlib
import Definitions.hex_b8.hex_eb.Def_Formalism_LocalToGlobal_Divisibility_DefGroup
import Definitions.hex_96.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsDiscreteValuationRingIntegralClosurePadicInt
import Definitions.hex_ee.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsPadicAlgClRingEquivComplexCompEqOfCountabl
import Definitions.hex_94.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NormEmbeddingIntegerLeOne
import Definitions.hex_93.hex_79.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsContinuousExtensionAdicCompletion
import Definitions.hex_27.hex_be.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsLevFnPow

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
open NumberField IsDedekindDomain TensorProduct Formalism.L2.DIV
open GlobalTheory GlobalTheory.AdeleEv
variable {l : ℕ} [Fact l.Prime]
namespace GlobalTheory.AdeleEv
theorem _root_.solution (K : IntermediateField ℚ_[l] (PadicAlgCl l)) : Function.Injective (embInt K) :=
  fun _ _ h => Subtype.ext (Subtype.ext h)
end GlobalTheory.AdeleEv
