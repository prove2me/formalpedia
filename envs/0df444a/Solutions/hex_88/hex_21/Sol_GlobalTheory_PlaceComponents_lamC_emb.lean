-- Prove2me | solution 1 for GlobalTheory.PlaceComponents.lamC_emb
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T14:19:06.790286+00:00
-- url     : https://prove2.me/submissions/9f70f74c-f195-47c9-800f-b97ed2acdd47

import Mathlib
import Definitions.hex_53.hex_0f.Def_Development_AbelianVarietyTheory_BlockTheory_JetGauges_ParabolicPointMembership
import Definitions.hex_09.hex_43.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HeckeCharacterTrivialNearOne
import Definitions.hex_d6.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_InducedTypeThetaGenusOnePermutes
import Definitions.hex_7c.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsTraceNorm
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Formalism.BasicNotions Formalism.MainNotions.TaylorLogMetric Formalism.L2.Ker GlobalTheory.IndefiniteRowSideFullHecke.ParabolicPointMembership GlobalTheory.QuadSubfield
open GlobalTheory GlobalTheory.PlaceComponents
variable (D : D7) {p : ℕ} [Fact p.Prime] (lam : Qbar →+* ℂ_[p])
namespace GlobalTheory.PlaceComponents
theorem _root_.solution (σ : D.host.E →+* ℂ) (x : D.host.E) : lamC lam (σ x) = lamE D lam σ x := dif_pos (emb_mem D σ x)
end GlobalTheory.PlaceComponents
