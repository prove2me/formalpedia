-- Prove2me | solution 1 for GlobalTheory.AdeleEv.range_embInt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T12:59:30.917776+00:00
-- url     : https://prove2.me/submissions/7465a292-c80a-4679-80e6-3fa2e6eb2d47

import Mathlib
import Definitions.hex_b8.hex_eb.Def_Formalism_LocalToGlobal_Divisibility_DefGroup
import Definitions.hex_96.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsDiscreteValuationRingIntegralClosurePadicInt
import Definitions.hex_ee.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsPadicAlgClRingEquivComplexCompEqOfCountabl
import Definitions.hex_94.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NormEmbeddingIntegerLeOne
import Definitions.hex_93.hex_79.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsContinuousExtensionAdicCompletion
import Definitions.hex_27.hex_be.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsLevFnPow
import Theorems.hex_88.hex_91.Thm_GlobalTheory_mem_integralClosure_padicInt_iff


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
theorem _root_.solution (K : IntermediateField ℚ_[l] (PadicAlgCl l)) : Set.range (embInt K) = {x | x ∈ K ∧ ‖x‖ ≤ 1} := by
  ext x
  constructor
  · rintro ⟨y, rfl⟩
    exact ⟨y.1.2, (GlobalTheory.mem_integralClosure_padicInt_iff K _).1 y.2⟩
  · rintro ⟨h1, h2⟩
    exact ⟨⟨⟨x, h1⟩, (GlobalTheory.mem_integralClosure_padicInt_iff K _).2 h2⟩, rfl⟩
end GlobalTheory.AdeleEv
