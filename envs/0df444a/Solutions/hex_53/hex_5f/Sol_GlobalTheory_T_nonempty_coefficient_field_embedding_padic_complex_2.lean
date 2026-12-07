-- Prove2me | solution 2 for GlobalTheory.T.nonempty_coefficient_field_embedding_padic_complex
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T13:01:10.345117+00:00
-- url     : https://prove2.me/submissions/4d14d0f4-4d36-436b-95c4-968f25e89182

import Mathlib
import Definitions.hex_f8.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_NonemptyCoefficientFieldEmbeddingPadicComplex
import Mathlib
import Definitions.hex_9a.hex_b8.Def_Formalism_LocalToGlobal_GroupLattices_PendingLemmas_InvarianceIffAdditiveMapsExist
import Definitions.hex_85.hex_70.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_NonemptyPadicIntRingHomOfIsAdicComplete
import Definitions.hex_96.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsDiscreteValuationRingIntegralClosurePadicInt
import Definitions.hex_7f.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_NonemptyCoefficientFieldEmbeddingPadicComplexStatement
import Theorems.hex_20.hex_45.Thm_GlobalTheory_nonempty_cEmb_of_pos_nV


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (p : ℕ) [Fact p.Prime] (G : Formalism.MainNotions.G.GAtP p), 0 < G.P.nV → Nonempty (Formalism.L2.G.Pend.CEmb G) := by
  first | exact @GlobalTheory.nonempty_cEmb_of_pos_nV | exact GlobalTheory.nonempty_cEmb_of_pos_nV | (intros; apply GlobalTheory.nonempty_cEmb_of_pos_nV <;> assumption)
end _root_.GlobalTheory.T
